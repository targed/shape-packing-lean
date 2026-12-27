#!/usr/bin/env python3
"""Generate verified_proofs.json manifest from frozen Spec/Targets and Proofs/.

Used by targed/shape-packing/site/ to render static Lean 4 proof badges and the
/agents proof index without calling the GitHub API at runtime.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

SHAPE_LABEL = {
    "Shape.square4": "4",
    "Shape.domino": "DOMINO",
    "Shape.lTromino": "L",
}

FEAS_RE = re.compile(
    r"AchievesMetric\s+(Shape\.\w+)\s+(Shape\.\w+)\s+(\d+)\s+⟨(-?\d+),\s*(\d+)⟩"
)
OPT_RE = re.compile(
    r"AchievesMetric\s+(Shape\.\w+)\s+(Shape\.\w+)\s+(\d+)\s+s\s*→\s*Q\.ble\s+(Q\.one|⟨-?\d+,\s*\d+⟩)\s+s"
)


def _parse_q_expr(expr: str) -> Fraction:
    expr = expr.strip()
    if expr == "Q.one":
        return Fraction(1, 1)
    m = re.match(r"⟨(-?\d+),\s*(\d+)⟩", expr)
    if not m:
        raise ValueError(f"Unexpected Q expression: {expr!r}")
    return Fraction(int(m.group(1)), int(m.group(2)))


def build_manifest(root: Path = ROOT, verify_axioms: bool = False) -> Dict[str, Any]:
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    repo_url = "https://github.com/targed/shape-packing-lean"
    entries: List[Dict[str, Any]] = []
    vls = None
    if verify_axioms:
        import verify_lean_submission as vls  # type: ignore[no-redef]

    for pf in sorted((root / "Proofs").rglob("*.lean")):
        stem = pf.stem
        rel_proof = pf.relative_to(root).as_posix()
        tf = root / "Spec" / "Targets" / f"{stem}.lean"
        if not tf.is_file():
            raise ValueError(f"Proof missing frozen target spec: {rel_proof}")
        t_src = tf.read_text(encoding="utf-8")
        rel_target = tf.relative_to(root).as_posix()

        if verify_axioms and vls is not None:
            ax_errs = vls.verify_proof_target_and_axioms(root, pf)
            if ax_errs:
                raise ValueError(f"Axiom/target check failed for {rel_proof}: {ax_errs}")
        axiom_status = "standard-core" if verify_axioms else "unverified"

        if rel_proof.startswith("Proofs/Feasibility/"):
            m = FEAS_RE.search(t_src)
            if not m:
                raise ValueError(f"Could not parse feasibility target: {rel_target}")
            inner = SHAPE_LABEL[m.group(1)]
            container = SHAPE_LABEL[m.group(2)]
            n = int(m.group(3))
            metric_f = Fraction(int(m.group(4)), int(m.group(5)))
            entries.append({
                "id": stem,
                "problem_id": f"{n}_{inner}_in_{container}",
                "inner_token": inner,
                "container_token": container,
                "n": n,
                "tier": 1,
                "badge": "KERNEL_VERIFIED_FEASIBLE",
                "bound_op": "=",
                "metric_exact": f"{metric_f.numerator}/{metric_f.denominator}" if metric_f.denominator != 1 else str(metric_f.numerator),
                "metric_value": float(metric_f),
                "axioms": axiom_status,
                "proof_path": rel_proof,
                "target_path": rel_target,
                "proof_url": f"{repo_url}/blob/main/{rel_proof}",
            })
        elif rel_proof.startswith("Proofs/Optimality/"):
            m = OPT_RE.search(t_src)
            if not m:
                raise ValueError(f"Could not parse optimality target: {rel_target}")
            inner = SHAPE_LABEL[m.group(1)]
            container = SHAPE_LABEL[m.group(2)]
            n = int(m.group(3))
            metric_f = _parse_q_expr(m.group(4))
            entries.append({
                "id": stem,
                "problem_id": f"{n}_{inner}_in_{container}",
                "inner_token": inner,
                "container_token": container,
                "n": n,
                "tier": 2,
                "badge": "KERNEL_VERIFIED_OPTIMAL",
                "bound_op": ">=",
                "metric_exact": f"{metric_f.numerator}/{metric_f.denominator}" if metric_f.denominator != 1 else str(metric_f.numerator),
                "metric_value": float(metric_f),
                "axioms": axiom_status,
                "proof_path": rel_proof,
                "target_path": rel_target,
                "proof_url": f"{repo_url}/blob/main/{rel_proof}",
            })
        else:
            raise ValueError(f"Uncategorized proof path outside Feasibility/ or Optimality/: {rel_proof}")

    entries.sort(key=lambda e: (e["tier"], e["inner_token"], e["container_token"], e["n"]))
    return {
        "schema": "shape-packing-lean/verified-proofs/v1",
        "repo_url": repo_url,
        "toolchain": toolchain,
        "counts": {
            "total": len(entries),
            "tier1_feasible": sum(1 for e in entries if e["tier"] == 1),
            "tier2_optimal": sum(1 for e in entries if e["tier"] == 2),
        },
        "proofs": entries,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate verified_proofs.json from Lean targets and proofs.")
    parser.add_argument("--verify-axioms", action="store_true", help="Run #print axioms and target binding check for every proof")
    args = parser.parse_args()
    manifest = build_manifest(ROOT, verify_axioms=args.verify_axioms)
    out = ROOT / "verified_proofs.json"
    out.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out} ({manifest['counts']['total']} proofs: {manifest['counts']['tier1_feasible']} Tier-1, {manifest['counts']['tier2_optimal']} Tier-2, verify_axioms={args.verify_axioms})")


if __name__ == "__main__":
    main()
