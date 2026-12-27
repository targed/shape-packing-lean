#!/usr/bin/env python3
"""Anti-cheat verifier for untrusted Lean 4 packing proofs.

Enforces:
1. Strict PR diff allowlist against origin/main (only Proofs/** and blueprint/** allowed, no symlinks).
2. Explicit ban on lakefile.lean and any edits to Spec/, scripts/, .github/, lakefile.toml, lean-toolchain.
3. Spec/Spec.sha256 verified against the base commit's manifest (never the PR's copy).
4. Fail-closed Lean 4 tokenizer stripping real comments and literals while descending into
   executable `{...}` expressions inside any `...!"..."` interpolated string.
5. Import allowlist (`Spec.*` and `Proofs.*` only) + expanded forbidden token/attribute denylist.
6. Kernel target type binding (`example : ShapePacking.Targets.<stem>_Spec := ShapePacking.Proofs.<stem>_proof`)
   and `#print axioms` check allowing only empty axioms or subsets of {propext, Classical.choice, Quot.sound}.
"""
from __future__ import annotations

import argparse
import hashlib
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parents[1]

ALLOWED_PR_PREFIXES = ("Proofs/", "blueprint/")
ALLOWED_IMPORT_PREFIXES = ("Spec.", "Proofs.")
FORBIDDEN_FILES = {"lakefile.lean"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

DENYLIST_WORDS = frozenset({
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "native_decide",
    "bv_decide",
    "partial",
    "opaque",
    "run_cmd",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "initialize",
    "builtin_initialize",
    "init",
    "local",
    "attribute",
    "set_option",
    "declare_syntax_cat",
    "register_simp_attr",
    "register_label_attr",
    "register_builtin_option",
    "register_error_explanation",
    "binder_predicate",
    "recommended_spelling",
    "IO",
    "BaseIO",
    "EIO",
    "EST",
    "ST",
    "System",
    "Lean",
    "Lake",
})

DENYLIST_SUBSTRINGS = (
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.reduceBool",
    "Lean.reduceNat",
    "Lean.trustCompiler",
    "Lean.",
    "Lake.",
    "IO.",
)

DENYLIST_HASH_CMDS = ("eval", "reduce")
ALLOWED_MATH_CHARS = set("ℚℝℕℤ≤≥≠∧∨∀∃→↔¬∈×·⊢⁻¹")


def tokenize_executable_lean(source: str) -> Tuple[List[Tuple[str, str]], List[str]]:
    """Extract executable tokens from Lean 4 source, failing closed on unclosed constructs."""
    tokens: List[Tuple[str, str]] = []
    lex_errors: List[str] = []
    n = len(source)
    i = 0
    interp_brace_stack: List[int] = []

    def _scan_string(start: int, interpolated: bool) -> int:
        j = start
        while j < n:
            ch = source[j]
            if ch == "\\":
                if j + 1 >= n:
                    lex_errors.append("unclosed escape at EOF inside string literal")
                    return n
                j += 2
                continue
            if ch == '"':
                return j + 1
            if interpolated and ch == "{":
                interp_brace_stack.append(1)
                return j + 1
            j += 1
        lex_errors.append("unclosed string literal")
        return n

    def _scan_raw_string(start: int) -> int:
        hashes = 0
        j = start + 1
        while j < n and source[j] == "#":
            hashes += 1
            j += 1
        if j >= n or source[j] != '"':
            return j
        closing = '"' + ("#" * hashes)
        end = source.find(closing, j + 1)
        if end == -1:
            lex_errors.append("unclosed raw string literal")
            return n
        return end + len(closing)

    def _scan_char(start: int) -> int:
        # start points right after opening single quote
        if start >= n:
            lex_errors.append("unclosed char literal")
            return n
        if source[start] == "\\":
            j = start + 1
            if j >= n:
                lex_errors.append("unclosed escape in char literal")
                return n
            esc = source[j]
            if esc == "x":
                j += 3  # \xHH
            elif esc == "u":
                if j + 1 < n and source[j + 1] == "{":
                    end_b = source.find("}", j + 2)
                    j = (end_b + 1) if end_b != -1 else n
                else:
                    j += 5  # \uHHHH
            else:
                j += 1
            if j < n and source[j] == "'":
                return j + 1
            lex_errors.append("unclosed escaped char literal")
            return n
        if start + 1 < n and source[start + 1] == "'":
            return start + 2
        lex_errors.append("unclosed char literal")
        return start + 1

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        # Line comment -- ...
        if ch == "-" and nxt == "-":
            end = source.find("\n", i + 2)
            i = end + 1 if end != -1 else n
            continue

        # Nested block comment /- ... -/ (includes /-- and /-!)
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "-":
                    depth += 1
                    i += 2
                elif source[i] == "-" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth > 0:
                lex_errors.append("unclosed block comment")
            continue

        # Closing brace of interpolated string `{...}`
        if ch == "{" and interp_brace_stack:
            interp_brace_stack[-1] += 1
            tokens.append(("punct", "{"))
            i += 1
            continue
        if ch == "}" and interp_brace_stack:
            interp_brace_stack[-1] -= 1
            if interp_brace_stack[-1] == 0:
                interp_brace_stack.pop()
                i = _scan_string(i + 1, interpolated=True)
                continue
            tokens.append(("punct", "}"))
            i += 1
            continue

        # Any interpolated string ending in `!"` (s!", m!", f!", q!", Foo.s!")
        if ch == "!" and nxt == '"':
            i = _scan_string(i + 2, interpolated=True)
            continue

        # Raw string: r"..." or r#"..."# (only when not preceded by ident/prime chars)
        if ch == "r" and (nxt == '"' or nxt == "#"):
            prev = source[i - 1] if i > 0 else " "
            if prev.isalnum() or prev in "_'":
                lex_errors.append("ambiguous raw-string prefix after identifier")
            i = _scan_raw_string(i)
            continue

        # Normal string literal
        if ch == '"':
            i = _scan_string(i + 1, interpolated=False)
            continue

        # Char literal (avoid treating prime in identifier `x'` as char start)
        if ch == "'":
            prev = source[i - 1] if i > 0 else " "
            if prev.isalnum() or prev in "_'":
                tokens.append(("punct", "'"))
                i += 1
                continue
            i = _scan_char(i + 1)
            continue

        # Guillemet-escaped identifier «...»
        if ch == "«":
            end = source.find("»", i + 1)
            ident = source[i + 1 : end] if end != -1 else source[i + 1 :]
            tokens.append(("guillemet", ident))
            if end == -1:
                lex_errors.append("unclosed guillemet identifier")
            i = (end + 1) if end != -1 else n
            continue

        if ch.isspace():
            i += 1
            continue

        if ch in ("⟨", "⟩"):
            tokens.append(("punct", ch))
            i += 1
            continue

        if ch == "#":
            j = i + 1
            while j < n and source[j].isspace():
                j += 1
            k = j
            while k < n and (source[k].isalnum() or source[k] == "_"):
                k += 1
            tokens.append(("hash", source[j:k]))
            i = k
            continue

        # Identifier / dotted name (stop before `!` so `Foo.s!"..."` triggers interpolation!)
        if ch.isalpha() or ch == "_" or ord(ch) > 127:
            j = i + 1
            while j < n and source[j] not in ("⟨", "⟩", "«", "»", "!") and (
                source[j].isalnum() or source[j] in ("_", ".", "'", "?") or ord(source[j]) > 127
            ):
                j += 1
            tokens.append(("ident", source[i:j]))
            i = j
            continue

        tokens.append(("punct", ch))
        i += 1

    if interp_brace_stack:
        lex_errors.append("unclosed string interpolation brace")
    return tokens, lex_errors


def scan_lean_source(source: str, filename: str = "<file>") -> List[str]:
    """Return list of security/cheat violations found in Lean source."""
    errors: List[str] = []
    tokens, lex_errors = tokenize_executable_lean(source)
    for le in lex_errors:
        errors.append(f"{filename}: {le}")

    flat = [val for _, val in tokens]
    for idx in range(len(flat) - 1):
        if flat[idx] == "import":
            nxt = flat[idx + 1]
            if nxt in ("all", "meta", "public"):
                errors.append(f"{filename}: forbidden import modifier 'import {nxt}'")
            elif not any(nxt.startswith(p) for p in ALLOWED_IMPORT_PREFIXES):
                errors.append(f"{filename}: import '{nxt}' outside allowlist {ALLOWED_IMPORT_PREFIXES}")

    for kind, val in tokens:
        if kind == "guillemet":
            errors.append(f"{filename}: guillemet-escaped identifier «{val}» forbidden")
            continue
        if kind == "hash" and val in DENYLIST_HASH_CMDS:
            errors.append(f"{filename}: forbidden command #{val}")
            continue
        if kind == "ident":
            if any(ord(c) > 127 and c not in ALLOWED_MATH_CHARS for c in val):
                errors.append(f"{filename}: non-ASCII identifier '{val}' forbidden")
            for part in val.split("."):
                if part in DENYLIST_WORDS:
                    errors.append(f"{filename}: forbidden token '{part}' (in '{val}')")
            for sub in DENYLIST_SUBSTRINGS:
                if sub in val:
                    errors.append(f"{filename}: forbidden reference '{sub}' (in '{val}')")
    return errors


def verify_spec_manifest(root: Path, base_ref: Optional[str] = None) -> List[str]:
    """Verify Spec/**/*.lean matches Spec/Spec.sha256 from base_ref (or local manifest if no base)."""
    errors: List[str] = []
    if base_ref:
        try:
            manifest = subprocess.check_output(
                ["git", "-C", str(root), "show", f"{base_ref}:Spec/Spec.sha256"],
                text=True,
            )
        except Exception as exc:
            return [f"Failed to read Spec/Spec.sha256 from {base_ref}: {exc}"]
    else:
        mpath = root / "Spec" / "Spec.sha256"
        if not mpath.is_file():
            return ["Missing Spec/Spec.sha256"]
        manifest = mpath.read_text(encoding="utf-8")

    expected: Dict[str, str] = {}
    for line in manifest.splitlines():
        line = line.strip()
        if not line:
            continue
        digest, _, rel = line.partition("  ")
        expected[rel.strip()] = digest.strip()

    for rel, exp_hash in sorted(expected.items()):
        fpath = root / rel
        if not fpath.is_file():
            errors.append(f"Missing frozen spec file: {rel}")
            continue
        actual = hashlib.sha256(fpath.read_bytes()).hexdigest()
        if actual != exp_hash:
            errors.append(f"SHA-256 mismatch on {rel}: expected {exp_hash}, got {actual}")

    for fpath in sorted((root / "Spec").rglob("*.lean")):
        rel = fpath.relative_to(root).as_posix()
        if rel not in expected:
            errors.append(f"Unmanifested file in Spec/: {rel}")
    return errors


def check_pr_diff_allowlist(root: Path, base_sha: str, head_sha: str) -> List[str]:
    errors: List[str] = []
    if (root / "lakefile.lean").exists():
        errors.append("Forbidden file present: lakefile.lean")
    out = subprocess.check_output(
        ["git", "-C", str(root), "diff", "--no-renames", "--name-only", f"{base_sha}...{head_sha}"],
        text=True,
    )
    for rel in out.splitlines():
        rel = rel.strip()
        if not rel:
            continue
        if Path(rel).name in FORBIDDEN_FILES:
            errors.append(f"Forbidden file in PR diff: {rel}")
            continue
        if not any(rel.startswith(p) for p in ALLOWED_PR_PREFIXES):
            errors.append(f"PR modifies frozen path outside {ALLOWED_PR_PREFIXES}: {rel}")
    ls = subprocess.check_output(
        ["git", "-C", str(root), "ls-files", "-s", "--", "Proofs/", "blueprint/"],
        text=True,
    )
    for line in ls.splitlines():
        if line.startswith("120000 "):
            errors.append(f"Forbidden symlink in PR path: {line}")
    return errors


SAFE_PROOF_REL_RE = re.compile(r"^Proofs/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean$")


def proof_rel_to_module(rel: str) -> str:
    """Validate a PR proof file path and convert it to a safe Lean module name."""
    if not SAFE_PROOF_REL_RE.match(rel) or ".." in rel.split("/"):
        raise ValueError(f"Unsafe proof module path: {rel!r}")
    return rel[:-5].replace("/", ".")


def build_changed_proof_modules(root: Path, proof_files: List[Path]) -> List[str]:
    """Explicitly run `lake build <mod>` for every changed Proofs/**/*.lean module on PRs."""
    mods: List[str] = []
    for pf in proof_files:
        rel = pf.relative_to(root).as_posix()
        try:
            mods.append(proof_rel_to_module(rel))
        except ValueError as exc:
            return [str(exc)]
    if not mods:
        return []
    proc = subprocess.run(
        ["lake", "build", *mods],
        cwd=str(root),
        capture_output=True,
        text=True,
        timeout=300,
    )
    if proc.returncode != 0:
        return [f"lake build failed for {mods}: {proc.stderr or proc.stdout}"]
    return []


def verify_proof_target_and_axioms(root: Path, lean_file: Path, lean_bin: str = "lean") -> List[str]:
    """Bind `<stem>_proof` directly to frozen `Spec.Targets.<stem>_Spec` and check `#print axioms`."""
    rel = lean_file.relative_to(root).as_posix()
    mod = rel[:-5].replace("/", ".")
    stem = lean_file.stem
    target_file = root / "Spec" / "Targets" / f"{stem}.lean"
    if not target_file.is_file():
        return [f"Missing frozen target spec for {rel}: Spec/Targets/{stem}.lean"]

    driver = (
        f"import Spec.Targets.{stem}\n"
        f"import {mod}\n"
        f"example : ShapePacking.Targets.{stem}_Spec := ShapePacking.Proofs.{stem}_proof\n"
        f"#print axioms ShapePacking.Proofs.{stem}_proof\n"
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(root), delete=False, encoding="utf-8") as tf:
        tf.write(driver)
        drv_path = Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", lean_bin, str(drv_path)],
            cwd=str(root),
            capture_output=True,
            text=True,
            timeout=120,
        )
    finally:
        drv_path.unlink(missing_ok=True)
    if proc.returncode != 0:
        return [f"Target binding or axiom check failed for {mod}: {proc.stderr or proc.stdout}"]
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    if "does not depend on any axioms" in combined:
        return []
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", combined)
    if not m:
        return [f"Unexpected #print axioms output for {stem}: {combined}"]
    used = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
    disallowed = used - ALLOWED_AXIOMS
    if disallowed:
        return [f"{stem} uses disallowed axioms: {sorted(disallowed)}"]
    return []


def check_redteam_fixtures(root: Path) -> List[str]:
    """Confirm all cheat fixtures fail scan, positive comment fixture passes, and lakefile.lean is blocked."""
    errors: List[str] = []
    rt_dir = root / "tests" / "redteam"
    if not rt_dir.is_dir():
        return ["Missing tests/redteam directory"]
    cheats = sorted(p for p in rt_dir.glob("[0-9][0-9]_*.lean"))
    if len(cheats) < 11:
        errors.append(f"Expected >= 11 red-team cheat fixtures, found {len(cheats)}")
    for path in cheats:
        if path.name == "11_lakefile_lean_injection.lean":
            # Exercise check_pr_diff_allowlist against a temp git repo containing lakefile.lean
            with tempfile.TemporaryDirectory() as td:
                tp = Path(td)
                subprocess.check_call(["git", "init", "-q", str(tp)])
                subprocess.check_call(["git", "-C", str(tp), "config", "user.email", "t@example.com"])
                subprocess.check_call(["git", "-C", str(tp), "config", "user.name", "t"])
                (tp / "README.md").write_text("base\n", encoding="utf-8")
                subprocess.check_call(["git", "-C", str(tp), "add", "README.md"])
                subprocess.check_call(["git", "-C", str(tp), "commit", "-q", "-m", "base"])
                base_sha = subprocess.check_output(["git", "-C", str(tp), "rev-parse", "HEAD"], text=True).strip()
                (tp / "lakefile.lean").write_text("-- rogue\n", encoding="utf-8")
                subprocess.check_call(["git", "-C", str(tp), "add", "lakefile.lean"])
                subprocess.check_call(["git", "-C", str(tp), "commit", "-q", "-m", "rogue"])
                head_sha = subprocess.check_output(["git", "-C", str(tp), "rev-parse", "HEAD"], text=True).strip()
                allow_errs = check_pr_diff_allowlist(tp, base_sha, head_sha)
                if not any("lakefile.lean" in e for e in allow_errs):
                    errors.append("RED-TEAM MISS: check_pr_diff_allowlist failed to block lakefile.lean!")
            continue
        hits = scan_lean_source(path.read_text(encoding="utf-8"), path.name)
        if not hits:
            errors.append(f"RED-TEAM MISS: cheat fixture {path.name} was NOT rejected!")
    pos = rt_dir / "positive_nested_comment.lean"
    if pos.is_file():
        hits = scan_lean_source(pos.read_text(encoding="utf-8"), pos.name)
        if hits:
            errors.append(f"POSITIVE FALSE-REJECT: {pos.name} failed with {hits}")
    return errors


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify untrusted Lean 4 packing proofs.")
    parser.add_argument("--base", help="Base git SHA for PR diff checks")
    parser.add_argument("--head", help="Head git SHA for PR diff checks")
    parser.add_argument("--check-all", action="store_true", help="Scan all Proofs/**/*.lean")
    parser.add_argument("--check-redteam", action="store_true", help="Verify all 11 red-team fixtures fail scan")
    parser.add_argument("--build-changed", action="store_true", help="Explicitly `lake build` changed Proofs/**/*.lean modules")
    parser.add_argument("--check-axioms", action="store_true", help="Verify Spec/Targets type binding and #print axioms")
    args = parser.parse_args()

    errors: List[str] = []
    errors.extend(verify_spec_manifest(ROOT, base_ref=args.base if args.base else None))

    if args.base and args.head:
        errors.extend(check_pr_diff_allowlist(ROOT, args.base, args.head))

    proof_files: List[Path] = []
    if args.check_all:
        proof_files = sorted((ROOT / "Proofs").rglob("*.lean"))
    elif args.base and args.head:
        out = subprocess.check_output(
            ["git", "-C", str(ROOT), "diff", "--no-renames", "--name-only", "--diff-filter=AM", f"{args.base}...{args.head}", "--", "Proofs/"],
            text=True,
        )
        proof_files = [ROOT / line.strip() for line in out.splitlines() if line.strip().endswith(".lean")]

    for pf in proof_files:
        errors.extend(scan_lean_source(pf.read_text(encoding="utf-8"), pf.relative_to(ROOT).as_posix()))

    if args.build_changed and not errors:
        errors.extend(build_changed_proof_modules(ROOT, proof_files))

    if args.check_axioms and not errors:
        for pf in proof_files:
            errors.extend(verify_proof_target_and_axioms(ROOT, pf))

    if args.check_redteam:
        errors.extend(check_redteam_fixtures(ROOT))

    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        sys.exit(1)
    print(f"OK: spec verified, {len(proof_files)} proof file(s) clean" + (", red-team passed" if args.check_redteam else ""))


if __name__ == "__main__":
    main()
