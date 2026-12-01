**Submission hold:** the owner requires full resolution of the original kernel-generation Conjecture 9.2 before any PR. No PR is open. The centrality proposal branch on the owner's fork is unsubmitted and is not a substitute for that objective.

# LeftToSolve submission preparation

The complete centrality result is **Crampé–Poulain d’Andecy, arXiv:2001.11372v1, Conjecture 9.3**, PDF page 42. The existing `arxiv-2001.11372` catalogue text concerns the distinct kernel-generation Conjecture 9.2. This submission needs a separate source-scoped centrality statement; it must not mark that broader entry solved.

- [Exact problem and normalization](problem.md).
- [Closed statement candidate](StatementCandidate.lean), theorem `CP2001_11372.centrality`.
- [Closed proof candidate](ProofCandidate.lean), theorem `OMA.solution`.
- [Source/type manifest](manifest.json) and [successful compilation/axiom receipt](../evidence/final-audit/receipt.json).
- [Draft PR body](PR_BODY.md).

Both candidates have compiled on Lean 4.36.0-rc2 at the repository's pinned mathlib and Tau Ceti revisions. They use the exact reviewed main type and directly apply the fully proved `FullCentrality`; they contain no placeholders. The proof audit reports only `propext`, `Classical.choice` and `Quot.sound`.

Native Steps 2–4, the standalone aggregate build, all 33 exact endpoint checks and both candidate checks are complete. The site must support the dependency package/toolchain and check the source-scoped statement/proof pair in its own environment. No site-checker acceptance, credited solve, merge or worldwide priority is claimed here. No PR or external message has been sent.
