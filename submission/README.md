# LeftToSolve submission preparation

The current target is **Crampé–Poulain d’Andecy, arXiv:2001.11372v1, Conjecture 9.2**, the original kernel-generation question. The complete English proof and all 43 native Lean endpoints, including FullKernelGeneration, have passed. The full standalone replay, all 67 exact-type/recursive-axiom checks and both closed original-question wrappers have passed; the compiled archive retains the local verified closures. Native Step 5 is deferred; it is not claimed by the standalone checks.

The original-kernel material lives in [kernel/](kernel/). Its closed statement and proof wrappers are generated from the exact independently reviewed type only after the per-workspace replay succeeds. They directly use the proved FullKernelGeneration and are compiled and recursively axiom-checked. The [write-up draft](kernel/PAPER_DRAFT.md) remains local submission preparation.

LeftToSolve currently requires official checker acceptance and a confirmed formal statement before its normal `Write-up: <id>` path. This target is still unformalized on the site. The [independent policy review](../docs/submission-review/SUBMISSION_POLICY_REVIEW.md) records the actual validator and trusted-merger checks. Local Lean evidence does not create site acceptance. A maintainer-facing integration PR supplies the exact statement, dependency pins and evidence without changing the site's catalogue/review status or bypassing its checker. A normal write-up must wait for the site's acceptance and independent confirmation.

## Historical centrality preparation

The files at this directory's top level, including [StatementCandidate.lean](StatementCandidate.lean), [ProofCandidate.lean](ProofCandidate.lean), [manifest.json](manifest.json) and [problem.md](problem.md), concern only Conjecture 9.3. Their exact Lean 4.36 compilation and standard-only axiom receipts remain preserved. They are not the submission for Conjecture 9.2. The former task-created centrality branch/worktree was removed and no centrality PR was submitted.
