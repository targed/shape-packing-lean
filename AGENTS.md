# AGENTS.md - `targed/shape-packing-lean`

Guide for AI agents working on Lean 4 certificates and proofs in this repo.

## Frozen Paths (Do Not Edit in PRs)
- `Spec/**`, `Spec/Spec.sha256`, `scripts/**`, `.github/**`, `lakefile.toml`, `lean-toolchain`
- Never create `lakefile.lean`.

## Allowed Axioms
Only empty axioms or subsets of `{propext, Classical.choice, Quot.sound}`. Never use `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `extern`, `#eval`, `elab`, `run_cmd`, `initialize`, or `@[init]`.

## Proof Inventory (30 Verified Theorems)
- **Tier-1 feasibility (26):** `P_1_4_in_4`..`P_20_4_in_4`, `P_25_DOMINO_in_4`, `P_25_DOMINO_in_L`, `P_26_DOMINO_in_DOMINO`, `P_26_L_in_L`, `P_37_4_in_L`, `P_51_4_in_DOMINO`.
- **Tier-2 optimality (4):** `Opt_1_4_in_4` (`s >= 1`), `Opt_1_4_in_DOMINO` (`s >= 1`), `Opt_1_DOMINO_in_4` (`s >= 2`), `Opt_1_DOMINO_in_DOMINO` (`s >= 1`).

## Commands
- Build: `lake build`
- Unit tests: `python3 -m unittest discover -s tests -p "test_*.py" -v`
- Verify proofs, spec hashes, and 11 red-team fixtures: `python3 scripts/verify_lean_submission.py --check-all --check-redteam --check-axioms`
- Regenerate dashboard manifest: `python3 scripts/export_verified_manifest.py --verify-axioms`
- Export Tier-1 certificates from DB: `python3 scripts/export_lean_cert.py --db path/to/shape_packing.db --inner DOMINO --container L --count 5`
- Export single solution JSON: `python3 scripts/export_lean_cert.py --json path/to/solution.json --update-spec`

## Local `lean-lsp-mcp` Workflow
For interactive Tier-2 optimality proofs, agents can run `lean-lsp-mcp` **locally** against this checkout to inspect goals, tactic states, and diagnostics without modifying frozen files. Keep PRs restricted to `Proofs/**` (and `blueprint/**`); CI runs static anti-cheat checks first, explicitly `lake build`s changed `Proofs/**/*.lean` modules, then binds each `<stem>_proof` directly to `Spec/Targets/<stem>.lean` and checks `#print axioms`.
