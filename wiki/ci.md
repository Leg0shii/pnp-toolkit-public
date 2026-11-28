# CI limits and gotchas
- File limit 524288 bytes. A rival PR over that size is not a hold. CI kernel budget ~20 min; aim < 3 min.
- Format: exact statement text, no sorry, no native_decide, no `#` commands, no double quotes, helpers in
  `namespace PEqualNP.Outside.<Mod>` at column 0 (CONTRIBUTING.md rule 7: rename Pre_<key> namespaces).
- Axioms allowed: propext, Classical.choice, Quot.sound.
- Run CONTRIBUTING checks before every push; ready.sh runs the fast guards, then the official checker
  (`node tools/check-lean.mjs <file> <statement.txt> check`).
- Value steps: module V_meta_N__kK; ready.sh and fixready.sh take it as the 3rd argument.
- Toolkit main's watch/ goes live on the PC ~20 s after a push: change watch/ on a branch, the PC thread merges.
- Cloud: Lean 4.36.0 tarball (no elan installer), `lake exe cache get`, `lake build PEqualNP.Defs` (~40 s).
  Desk refuses python urllib (use curl). REST files API and GraphQL are 403 from the cloud: use
  `git fetch --depth 1 https://github.com/open-goat/pequalnp-proofs pull/<N>/head`.
- Only one agent may use the PC heavily. Cloning/building external code (e.g. CaDiCaL) is refused: use pysat.
- Long jobs: don't pipe a background job into tail (it buffers everything).
