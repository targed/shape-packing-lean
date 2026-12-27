# shape-packing-lean

Machine-checked Lean 4 feasibility certificates and optimality proofs for [targed/shape-packing](https://github.com/targed/shape-packing).

## Why This Repo Is Separate

Keeping Lean 4 and Mathlib artifacts (`.lake/`, build caches) in their own repository keeps volunteer clones, Azure App Service deploys, and GitHub Pages builds in `targed/shape-packing` small and fast.

## Tier 1 Architecture (Pure Lean 4 `Q`)

Tier 1 proves `AchievesMetric inner container N s` for rational-vertex shapes (`4`, `DOMINO`, `L`) using a pure-`Int` exact rational type `Q` (avoiding `Rat`'s `Nat.gcd` normalization in the kernel) with zero external dependencies and no floating-point rounding.

- `Spec/Basic.lean`: `Vec2`, `Pose` (`ca^2 + sa^2 = 1`), `SepWitness`, `ccwEdges`, `shoelace2`, and `L` cutout containment.
- `Spec/Shapes.lean`: `square4`, `domino`, and `lTromino` convex part decompositions matching `targed/shape-packing/scripts/verify_exact.py`.
- `Spec/Metric.lean`: exact `friedmanMetric` (including `2 * S` for `4_in_L`) and `verifyCertificate`.
- `Spec/Targets/`: frozen theorem statements binding `(inner, container, N, s)`.
- `Proofs/Feasibility/`: 26 exported rational certificates across `4`, `DOMINO`, and `L` checked by the Lean 4 kernel (`decide`, never `native_decide`).
- `Proofs/Optimality/`: 4 Tier-2 analytical small-`N` lower-bound proofs (`Opt_1_4_in_4`, `Opt_1_4_in_DOMINO`, `Opt_1_DOMINO_in_4`, `Opt_1_DOMINO_in_DOMINO`).
- `scripts/export_lean_cert.py`: exports single JSON solutions (`--json`) or read-only DB batches (`--db --inner ... --container ...`) across all 9 Tier-1 shape pairs.
- `scripts/verify_lean_submission.py`: anti-cheat CI checker with a Lean 4 tokenizer, `origin/main` `Spec.sha256` verification, explicit PR module building (`--build-changed`), and `#print axioms` checking.
- `tests/redteam/`: 11 cheat fixtures that CI rejects, plus a positive nested-comment check.

## Local Usage

```bash
lake build
python3 -m unittest discover -s tests -p "test_*.py" -v
python3 scripts/verify_lean_submission.py --check-all --check-redteam --check-axioms
```

## Security Model

Pull requests may modify only `Proofs/**` and `blueprint/**`. Adding `lakefile.lean` or modifying `Spec/`, `scripts/`, `.github/`, `lakefile.toml`, or `lean-toolchain` fails CI immediately. GitHub Actions are pinned to 40-char commit SHAs, and PRs explicitly `lake build` changed `Proofs/**/*.lean` modules before verifying target bindings and axioms.
