Resolve the centrality subquestion in CP Conjecture 9.3 (source-scoped statement)

This proposal concerns **centrality**, Crampé–Poulain d’Andecy, arXiv:2001.11372v1, §9, Conjecture 9.3 (PDF page 42). The current `arxiv-2001.11372` catalogue summary is about kernel-generation Conjecture 9.2; please give this distinct centrality assertion its own source-scoped record. No resolution of Conjecture 9.2 is claimed.

The proof evaluates Ian Xiao's induction/restriction curl as a central Hecke relative norm. Parabolic Mackey count matrices eliminate all collision components. The unique transversal contributes the exact unit multiple `e Z e = (∏ [kᵢ]q²) X`. A separate length argument justifies the algebra-inverse braid lift. This proves centrality for arbitrary positive block sizes on exactly N+1 blocks, over every commutative coefficient ring with the stated unit assumptions, including the full original parameter range.

Project: https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean

The repository includes the English PDF and LaTeX, native Lean sources, actual owner-proof reuse, the reviewed English–Lean map, source/open-status evidence, closed statement and proof candidates, and compiled artifacts with hashes.

Validation completed:

- Native Steps 2–4: 29 manuscript endpoints and four prerequisites, all compiled and verified by the continuing proof coordinator.
- Serial standalone Lake replay: all 33 modules and the aggregate library built.
- Strict exact-type aliases of all 33 reviewed endpoints passed.
- Both `StatementCandidate.lean` and `ProofCandidate.lean` compiled. `OMA.solution` has only `propext`, `Classical.choice` and `Quot.sound`.
- Lean 4.36.0-rc2; mathlib `048fffa1dbcd080d3058fab41d8c188168595c22`; Tau Ceti `b2350004c40546f72a9ed4f47921b94b9517174e`.

See `verification/README.md`, `evidence/replay-build/receipt.json`, `evidence/final-audit/receipt.json` and `submission/manifest.json`. Integration requires the site environment to support these pins/dependencies and run its own statement/proof checker. This prepared body does not claim that site acceptance has occurred.
