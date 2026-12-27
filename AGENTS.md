# AGENTS.md - `targed/shape-packing-lean`

Guide for AI agents working on Lean 4 certificates and proofs in this repo.

## Frozen Paths (Do Not Edit in PRs)
- `Spec/**`, `Spec/Spec.sha256`, `scripts/**`, `.github/**`, `lakefile.toml`, `lean-toolchain`
- Never create `lakefile.lean`.

## Allowed Axioms
Only empty axioms or subsets of `{propext, Classical.choice, Quot.sound}`. Never use `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `extern`, `#eval`, `elab`, `run_cmd`, `initialize`, or `@[init]`.

## Commands
- Build: `lake build`
- Verify proofs, spec hashes, and 11 red-team fixtures: `python3 scripts/verify_lean_submission.py --check-all --check-redteam --check-axioms`
- Export Tier-1 certificates from `targed/shape-packing`: `python3 scripts/export_lean_cert.py --db path/to/shape_packing.db --count 20`
