# Lean 4 Follow-Ups Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Complete all four optional follow-ups for `targed/shape-packing-lean`: multi-shape + single-JSON exporter, Tier-2 small-`N` analytical optimality proofs, hardened SHA-pinned PR-building CI, and `main` branch protection.

**Architecture:** All changes live in `targed/shape-packing-lean` with zero Mathlib, zero `native_decide`, zero `sorry`, and zero edits to `targed/shape-packing` code or `shape_packing.db`. `Spec/Targets/` stays uniform across both `Proofs/Feasibility/` and `Proofs/Optimality/` so `verify_lean_submission.py` verifies every theorem identically via `ShapePacking.Targets.<stem>_Spec := ShapePacking.Proofs.<stem>_proof`.

**Tech Stack:** Lean 4 `v4.37.1` (pure-`Int` `Q` kernel), Lake 5, Python 3.12 stdlib, GitHub Actions, `gh` CLI.

**Spec:** Brainstormed inline in session (`targed/shape-packing-lean` follow-ups: exporter, Tier-2 optimality, CI hardening, branch protection).

## Global Constraints

- Keep zero third-party deps in Python scripts and zero Mathlib deps in Lean.
- Keep `Spec/Basic.lean`, `Spec/Shapes.lean`, and `Spec/Metric.lean` untouched.
- Never use `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, or `lakefile.lean`.
- Update `Spec/Spec.sha256` whenever new `Spec/Targets/*.lean` files are added.
- Run static anti-cheat checks before `lean-action` and `--check-axioms` after build.

---

### Task 1: Multi-shape (`4`, `DOMINO`, `L`) + single-JSON `export_lean_cert.py`

**Files:**
- Modify: `scripts/export_lean_cert.py`
- Create: `tests/test_export_lean_cert.py`
- Create (generated + verified): `Spec/Targets/P_25_DOMINO_in_L.lean`, `Proofs/Feasibility/P_25_DOMINO_in_L.lean`, `Spec/Targets/P_51_4_in_DOMINO.lean`, `Proofs/Feasibility/P_51_4_in_DOMINO.lean` (or smallest fast exact DB rows across non-`4_in_4` pairs)
- Modify: `Proofs.lean`, `Spec/Spec.sha256`

**Interfaces:**
- Produces:
  - `transform_verify_exact_coords(inner: str, container: str, metric_s: float, raw_vals: List[float]) -> Tuple[Fraction, Fraction, List[Tuple[Fraction, Fraction, Fraction, Fraction]]]` returning `(metric_rat, s_rat, poses)`.
  - CLI modes: `--json path/to/solution.json [--problem-id ID] [--dry-run] [--update-spec]` and `--db path --inner <4|DOMINO|L> --container <4|DOMINO|L> [--count N] [--dry-run] [--update-spec]`.

- [ ] **Step 1: Write unit tests covering all 9 frame conversions, single-JSON parsing, exact witness generation, and `4_in_4` angle fix (`ang = pi/2` stays axis-aligned)**
- [ ] **Step 2: Run `python3 -m pytest tests/test_export_lean_cert.py -v` and confirm failure**
- [ ] **Step 3: Implement `transform_verify_exact_coords`, exact containment checks for `4`/`DOMINO`/`L`, `--inner`/`--container` DB flags, and `--json` mode in `scripts/export_lean_cert.py`**
- [ ] **Step 4: Run pytest + export smoke test against `shape_packing.db` (read-only) for `4_in_4`, `DOMINO_in_L`, `DOMINO_in_DOMINO`, `4_in_DOMINO`, `4_in_L`, `DOMINO_in_4`, `L_in_L`**
- [ ] **Step 5: Export fast verified non-`4_in_4` sample certificate(s) (keep total CI time < 2 min), update `Proofs.lean` and `Spec/Spec.sha256`, verify with `lake build` and `verify_lean_submission.py`**

### Task 2: Tier-2 small-`N` analytical optimality proofs (pure Lean 4, zero Mathlib)

**Files:**
- Create: `Spec/Targets/Opt_1_4_in_4.lean`, `Spec/Targets/Opt_1_4_in_DOMINO.lean`, `Spec/Targets/Opt_1_DOMINO_in_4.lean`, `Spec/Targets/Opt_1_DOMINO_in_DOMINO.lean`
- Create: `Proofs/Optimality/Opt_1_4_in_4.lean`, `Proofs/Optimality/Opt_1_4_in_DOMINO.lean`, `Proofs/Optimality/Opt_1_DOMINO_in_4.lean`, `Proofs/Optimality/Opt_1_DOMINO_in_DOMINO.lean`
- Modify: `Proofs.lean`, `Spec/Spec.sha256`

**Interfaces:**
- Each target proves `∀ s : Q, AchievesMetric <inner> <container> 1 s → Q.ble <min_s> s = true`:
  - `Opt_1_4_in_4`: `min_s = 1` (square x-span `|ca| + |sa| ≥ 1`)
  - `Opt_1_4_in_DOMINO`: `min_s = 1` (square y-span `|ca| + |sa| ≥ 1`)
  - `Opt_1_DOMINO_in_4`: `min_s = 2` (domino `max(2|ca|+|sa|, 2|sa|+|ca|) ≥ 2` via `(5x-3)(x-1) > 0` contradiction)
  - `Opt_1_DOMINO_in_DOMINO`: `min_s = 1` (`5 = 5(ca^2+sa^2) ≤ (2|ca|+|sa|)^2 + (2|sa|+|ca|)^2 ≤ 5S^2`)

- [ ] **Step 1: Add the 4 frozen target specs in `Spec/Targets/Opt_*.lean` and update `Spec/Spec.sha256`**
- [ ] **Step 2: Write the 4 pure-`Int` Lean 4 optimality proofs in `Proofs/Optimality/Opt_*.lean` with zero `sorry`/`native_decide`/`axiom` (inline minimal shared `Q` lemmas or local helper module `Proofs/Optimality/Common.lean` — wait, check `verify_proof_target_and_axioms` skips helper modules or check each file self-contained so zero verifier special-case needed)**
- [ ] **Step 3: Import all 4 in `Proofs.lean`, run `lake build` and `verify_lean_submission.py --check-all --check-redteam --check-axioms`**

### Task 3: Harden Lean CI workflow and PR module builds

**Files:**
- Modify: `.github/workflows/verify.yml`
- Modify: `scripts/verify_lean_submission.py`
- Modify: `tests/redteam/` (or `tests/test_export_lean_cert.py` / verifier check for safe module paths)

**Interfaces:**
- Pin all 3 GitHub Actions to full 40-char SHAs:
  - `actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7.0.1`
  - `actions/setup-python@6d4fd22b20465ccc0f7354476588e8df7c9ca0e0 # v7.1.0`
  - `leanprover/lean-action@841eaf6e2f0625d0822542fb7d8c2ebde453927c # v1.8.0`
- On `pull_request`, explicitly `lake build` every added/modified `Proofs/**/*.lean` module (safe module-name regex `^[A-Za-z0-9_/.]+$`, no shell interpolation) before `--check-axioms`.
- Update `AGENTS.md` and `README.md` with new exporter flags, Tier-2 optimality proofs, and CI behavior.

- [ ] **Step 1: Add `--print-pr-modules` helper (or `verify_lean_submission.py` validates safe paths and invokes `lake build <mod>` directly via `subprocess` when `--build-changed` is passed)**
- [ ] **Step 2: Update `.github/workflows/verify.yml` with pinned 40-char SHAs and explicit PR module build step using `--build-changed`**
- [ ] **Step 3: Run `verify_lean_submission.py --check-all --check-redteam --check-axioms` and test `--build-changed` against a temp git repo in Python tests**
- [ ] **Step 4: Commit and push to `origin main`, watch GitHub Actions run to green (confirm Node 20 warning gone or note action behavior)**

### Task 4: Critic review + fix findings + branch protection on `main`

- [ ] **Step 1: Spin up a fresh research critic subagent to audit the full diff (math soundness of exporter frame rules, Lean proofs, CI workflow safety, PR module build injection resistance)**
- [ ] **Step 2: Fix any CRITICAL/HIGH findings, re-verify locally, commit and push, confirm green CI**
- [ ] **Step 3: Enable branch protection on `targed/shape-packing-lean` `main` via `gh api -X PUT repos/targed/shape-packing-lean/branches/main/protection` requiring the `verify` status check and CODEOWNERS review (keep `enforce_admins: false` unless user asks to lock admins too), and verify via `gh api`**
- [ ] **Step 4: Update `targed/shape-packing` docs only if needed (no stale claims)**
