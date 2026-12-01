# Kernel generation and centrality in fused Hecke algebras

The combined [English PDF](english/fused-antisymmetrizer-kernel-and-centrality.pdf) and [LaTeX](english/fused-antisymmetrizer-kernel-and-centrality.tex) give a complete proof of **Crampé–Poulain d’Andecy Conjecture 9.2 (kernel generation)** in its original parameter and decreasing-positive-block range, together with **Conjecture 9.3 (centrality)**. Two independent English reviews accepted the kernel argument. **Kernel-generation Lean verification is still in progress; it is not certified by the earlier centrality evidence.**

Ian Xiao’s induction/restriction strings, eligible dots, parabolic Mackey resolution and evaluated curls organize the identity `e Z e = (∏ [kᵢ]q²) X`. The added argument evaluates the trace-dual curl on simple blocks, proves the scalar is nonzero at every original parameter, and propagates ideal generation using the corrected sorted horizontal-strip argument. The [source notes and corrections](sources/README.md) retain exact scope and provenance.

The existing **33 centrality/compression endpoints completed native Lean Steps 2–4** at Lean4.36.0-rc2/mathlib048fffa/TauCeti b235000. Their [verification evidence](verification/README.md) and exact proof sources remain preserved. The owner’s tensor, parabolic orbit-table and diagram proofs are actually used; see [reuse evidence](verification/OWNER_PROOF_REUSE.md). The additional kernel work uses a focused Lean4.37 workspace within this same repository; [supplier evidence and remaining obligations](docs/kernel-generation/lean-coverage/VERIFIED-COVERAGE-UPDATE.md) distinguish compiled library foundations from new theorem credit. Only the standard `propext`, `Classical.choice`, `Quot.sound` are permitted; no additional axioms.

All work stays on the sole `main` branch of this public repository. **Every LeftToSolve PR remains withheld until the original kernel-generation question and its required verification are fully resolved.** The old centrality-only [submission preparation](submission/README.md) is historical, not a substitute for that target.

The reviewed twelve-page [PDF is published on getcurious.cc](https://getcurious.cc/downloads/fused-antisymmetrizer-kernel-and-centrality.pdf). The [publication receipt](docs/publication-kernel-20261202.json) verifies the exact bytes and the hyperlink to the owner’s diagram-theory GitHub repository; the site labels kernel-generation Lean verification as in progress.

Formal verification in progress.

[Article](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean)

## Dependency overview

20 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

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
  HeckeInversionAntiAutomorphism["Hecke inversion anti-automorphism<br/>fixes e and a"]
  UniqueCollisionFreeDoubleCoset["Unique collision-free double<br/>coset and its minimum length"]
  InverseReplacementAfterSandwich["Inverse replacement after the<br/>sandwich"]
  InverseLiftLengthTriangularity["Strict length bound for the<br/>difference of the inverse lifts"]
  ExactParabolicCompression["Exact parabolic compression"]
  SurvivingParabolicIntersection["Surviving parabolic intersection<br/>and its right-coset<br/>representatives"]
  SurvivingNormSummand["Evaluation of an individual<br/>surviving norm summand"]
  ParabolicCurlPoincareIndex["Weighted transversal count and<br/>closed parabolic curl index"]
  TypeACoxeterPresentationAndLength["Type-A Coxeter presentation and<br/>inversion length"]
  ParabolicMinimalRepresentatives["Unique one-sided parabolic coset<br/>minima and length additivity"]
  ParabolicHeckeSubalgebra["Parabolic Hecke subalgebras,<br/>induction, and restriction"]
  BalancedTensorUniversalProperty["Universal property of the tensor<br/>product for balanced maps into<br/>abelian groups"]
  TypeACoxeterPresentationAndLength --> HeckeStandardBasisMultiplication
  BlockParameterUnits --> ParabolicSymmetrizer
  ParabolicHeckeSubalgebra --> ParabolicSymmetrizer
  ParabolicHeckeSubalgebra --> ParabolicAntisymmetrizer
  ParabolicSymmetrizer --> FusedAntisymmetrizerIdentification
  ParabolicAntisymmetrizer --> FusedAntisymmetrizerIdentification
  UniqueCollisionFreeDoubleCoset --> FusedAntisymmetrizerIdentification
  TypeACoxeterPresentationAndLength --> ParabolicDoubleCosetMatrices
  ParabolicDoubleCosetMatrices --> ParabolicLengthAdditiveDecomposition
  ParabolicMinimalRepresentatives --> ParabolicLengthAdditiveDecomposition
  ParabolicHeckeSubalgebra --> ParabolicLengthAdditiveDecomposition
  ParabolicLengthAdditiveDecomposition --> MackeyCollisionCancellation
  HeckeInversionAntiAutomorphism --> MackeyCollisionCancellation
  ParabolicSymmetrizer --> HeckeInversionAntiAutomorphism
  ParabolicAntisymmetrizer --> HeckeInversionAntiAutomorphism
  ParabolicLengthAdditiveDecomposition --> UniqueCollisionFreeDoubleCoset
  MackeyCollisionCancellation --> InverseReplacementAfterSandwich
  InverseLiftLengthTriangularity --> InverseReplacementAfterSandwich
  FusedAntisymmetrizerIdentification --> InverseLiftLengthTriangularity
  SurvivingNormSummand --> ExactParabolicCompression
  ParabolicCurlPoincareIndex --> ExactParabolicCompression
  UniqueCollisionFreeDoubleCoset --> SurvivingParabolicIntersection
  InverseReplacementAfterSandwich --> SurvivingNormSummand
  SurvivingParabolicIntersection --> SurvivingNormSummand
  SurvivingParabolicIntersection --> ParabolicCurlPoincareIndex
  HeckeStandardBasisMultiplication --> ParabolicHeckeSubalgebra
  BalancedTensorUniversalProperty --> ParabolicHeckeSubalgebra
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

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.
