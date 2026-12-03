# Kernel generation and centrality in fused Hecke algebras

## AI usage disclaimer

All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).

**✓ Lean verified**: all 43 centrality and kernel-generation endpoints.

The combined [English PDF](english/fused-antisymmetrizer-kernel-and-centrality.pdf) and [LaTeX](english/fused-antisymmetrizer-kernel-and-centrality.tex) give a complete proof of **Crampé–Poulain d’Andecy Conjecture 9.2 (kernel generation)** in its original parameter and decreasing-positive-block range, together with **Conjecture 9.3 (centrality)**. Two independent English reviews accepted the kernel argument. **All 43 endpoints, including original-scope kernel generation, have compiled and passed native dependency-graph verification. The final standalone replay and both closed statement/proof wrapper checks have passed.**

Ian Xiao’s induction/restriction strings, eligible dots, parabolic Mackey resolution and evaluated curls organize the identity `e Z e = (∏ [kᵢ]q²) X`. The added argument evaluates the trace-dual curl on simple blocks, proves the scalar is nonzero at every original parameter, and propagates ideal generation using the corrected sorted horizontal-strip argument. The [source notes and corrections](sources/README.md) retain exact scope and provenance.

The existing **33 centrality/compression endpoints completed native Lean Steps 2–4** at Lean4.36.0-rc2/mathlib048fffa/TauCeti b235000. Their [verification evidence](verification/README.md) and exact proof sources remain preserved. The owner’s tensor, parabolic orbit-table and diagram proofs are actually used; see [reuse evidence](verification/OWNER_PROOF_REUSE.md). The additional kernel work uses a focused Lean4.37 workspace within this same repository; [supplier and endpoint evidence](docs/kernel-generation/lean-coverage/VERIFIED-COVERAGE-UPDATE.md) distinguish compiled library foundations from new theorem credit. Only the standard `propext`, `Classical.choice`, `Quot.sound` are permitted; no additional axioms.

All work stays on the sole `main` branch of this public repository. **Original-question verification is complete.** LeftToSolve must separately integrate and accept the exact statement/proof in its checker; no site acceptance is claimed. [Submission preparation](submission/README.md) distinguishes the original kernel statement from historical centrality wrappers and the site's own acceptance process.

The twelve-page [PDF is published on getcurious.cc](https://getcurious.cc/downloads/fused-antisymmetrizer-kernel-and-centrality.pdf). The [earlier publication receipt](docs/publication-kernel-20261202.json) identifies the reviewed historical snapshot. The current editorial revision adds the requested AI usage disclaimer and ticked Lean verification label; its mathematical body and diagram-theory citation are unchanged.

Native Steps 2–4 and standalone verification are complete: 43 endpoints, 67 exact-type/recursive-axiom checks across both workspaces, and both closed original-question wrappers. [Completion record](verification/KERNEL_COMPLETION.md) · [Replay receipt](evidence/workspace-verification/receipt.json) · [Compiled closure archive](evidence/kernel-verified-local-closure.tar.gz). Native Step 5 remains deferred.

[Article](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean)

## Dependency overview

23 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  HeckeStandardBasisMultiplication["Hecke standard basis and<br/>multiplication"]
  ParabolicSymmetrizer["Parabolic symmetrizer and corner<br/>unit"]
  ParabolicAntisymmetrizer["Antisymmetrizer sign action and<br/>parabolic centrality"]
  FusedAntisymmetrizerIdentification["Positive braid lift and the<br/>source fused antisymmetrizer"]
  BlockParameterUnits["Units from the block denominators"]
  ParabolicDoubleCosetMatrices["Parabolic double-coset matrices<br/>and block intersections"]
  ParabolicLengthAdditiveDecomposition["Length-additive parabolic<br/>decomposition and minimal<br/>representatives"]
  MackeyCollisionCancellation["Mackey collision cancellation"]
  CollisionSimpleIntertwining["Length-additive simple<br/>intertwining at a collision"]
  HeckeInversionAntiAutomorphism["Hecke inversion anti-automorphism<br/>fixes e and a"]
  UniqueCollisionFreeDoubleCoset["Unique collision-free double<br/>coset and its minimum length"]
  InverseReplacementAfterSandwich["Inverse replacement after the<br/>sandwich"]
  InverseLiftLengthTriangularity["Strict length bound for the<br/>difference of the inverse lifts"]
  ExactParabolicCompression["Exact parabolic compression"]
  SurvivingParabolicIntersection["Surviving parabolic intersection<br/>and its right-coset<br/>representatives"]
  SurvivingNormSummand["Evaluation of an individual<br/>surviving norm summand"]
  ParabolicCurlPoincareIndex["Weighted transversal count and<br/>closed parabolic curl index"]
  ParabolicHeckeSubalgebra["Parabolic Hecke subalgebras,<br/>induction, and restriction"]
  RelativeNormCharacterFormula["Relative-norm character formula<br/>with primitive matrix idempotents"]
  MinimalKernelSpectrum["Nonzero fused antisymmetrizer<br/>scalar on every minimal kernel<br/>block"]
  MinimalKernelGeneration["Generation of the actual tensor<br/>kernel at the first failure level"]
  SortedHorizontalStripPredecessor["Sorted forbidden-shape predecessor"]
  FullKernelGeneration["Original Conjecture 9.2:<br/>kernel generation at every level"]
  HeckeStandardBasisMultiplication --> FusedAntisymmetrizerIdentification
  UniqueCollisionFreeDoubleCoset --> FusedAntisymmetrizerIdentification
  ParabolicDoubleCosetMatrices --> ParabolicLengthAdditiveDecomposition
  ParabolicSymmetrizer --> MackeyCollisionCancellation
  ParabolicAntisymmetrizer --> MackeyCollisionCancellation
  BlockParameterUnits --> MackeyCollisionCancellation
  ParabolicLengthAdditiveDecomposition --> MackeyCollisionCancellation
  CollisionSimpleIntertwining --> MackeyCollisionCancellation
  HeckeInversionAntiAutomorphism --> MackeyCollisionCancellation
  ParabolicDoubleCosetMatrices --> UniqueCollisionFreeDoubleCoset
  MackeyCollisionCancellation --> InverseReplacementAfterSandwich
  UniqueCollisionFreeDoubleCoset --> InverseReplacementAfterSandwich
  InverseLiftLengthTriangularity --> InverseReplacementAfterSandwich
  FusedAntisymmetrizerIdentification --> ExactParabolicCompression
  SurvivingNormSummand --> ExactParabolicCompression
  ParabolicCurlPoincareIndex --> ExactParabolicCompression
  ParabolicLengthAdditiveDecomposition --> SurvivingParabolicIntersection
  UniqueCollisionFreeDoubleCoset --> SurvivingParabolicIntersection
  InverseReplacementAfterSandwich --> SurvivingNormSummand
  SurvivingParabolicIntersection --> SurvivingNormSummand
  SurvivingParabolicIntersection --> ParabolicCurlPoincareIndex
  ExactParabolicCompression --> MinimalKernelSpectrum
  RelativeNormCharacterFormula --> MinimalKernelSpectrum
  MinimalKernelSpectrum --> MinimalKernelGeneration
  MinimalKernelGeneration --> FullKernelGeneration
  SortedHorizontalStripPredecessor --> FullKernelGeneration
```

[Proof dependency graph](proof-graph.json) includes exact Lean suppliers and coverage.

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- FusedCentrality/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Use the pinned manifests and [two-workspace replay instructions](verification/WORKSPACE_REPLAY.md); the root Lake package covers the original 33 endpoints, while `formalization-kernel` covers the extension and its compatible suppliers. Do not update dependency revisions during verification. Recursive axiom audits permit only `propext`, `Classical.choice` and `Quot.sound`.

## English disclosure revision

The [editorial revision receipt](publication/ai-usage-disclaimer/citation-revision.json) records the current PDF and source hashes. The mathematical bodies and all tracked Lean sources are unchanged. Earlier review, build and publication hashes describe their historical snapshots.
