# Centrality of fused antisymmetrizers by parabolic Mackey compression

The complete English proof of **Crampé–Poulain d’Andecy Conjecture 9.3** is available as [PDF](english/fused-antisymmetrizer-centrality.pdf) and [LaTeX](english/fused-antisymmetrizer-centrality.tex). It proves centrality of the fused antisymmetrizer for all positive block sizes and every coefficient ring where the block symmetrizers are defined.

Ian Xiao’s induction/restriction strings, eligible dots, Mackey resolution and evaluated curl maps organize the proof. The new Hecke norm and collision calculation gives the exact identity `e Z e = (∏ [kᵢ]q²) X`, making centrality follow from a central relative norm. The manuscript carefully types the diagrammatic maps.

Native Lean Steps 2–4 are in progress. **The main theorem has not yet received Lean proof credit.** Existing owner proofs are preferred, with exact source/artifact receipts; the native pins now match the owner’s Lean 4.36 Kronecker workspace. See [owner directions](OWNER-DIRECTION.md), [source/status evidence](sources/README.md), and [verification](verification/README.md).

This project concerns centrality (Conjecture 9.3). It does not claim the separate kernel-generation Conjecture 9.2 or acceptance by Left to Solve. The harmless source normalization wording correction is recorded in [sources/README.md](sources/README.md).

Formal verification in progress.

[Article](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean)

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
  CollisionSimpleIntertwining["Length-additive simple<br/>intertwining at a collision"]
  HeckeInversionAntiAutomorphism["Hecke inversion anti-automorphism<br/>fixes e and a"]
  UniqueCollisionFreeDoubleCoset["Unique collision-free double<br/>coset and its minimum length"]
  InverseReplacementAfterSandwich["Inverse replacement after the<br/>sandwich"]
  InverseLiftLengthTriangularity["Strict length bound for the<br/>difference of the inverse lifts"]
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
  CollisionSimpleIntertwining --> MackeyCollisionCancellation
  HeckeInversionAntiAutomorphism --> MackeyCollisionCancellation
  ParabolicDoubleCosetMatrices --> CollisionSimpleIntertwining
  ParabolicSymmetrizer --> HeckeInversionAntiAutomorphism
  ParabolicAntisymmetrizer --> HeckeInversionAntiAutomorphism
  ParabolicLengthAdditiveDecomposition --> UniqueCollisionFreeDoubleCoset
  MackeyCollisionCancellation --> InverseReplacementAfterSandwich
  InverseLiftLengthTriangularity --> InverseReplacementAfterSandwich
  FusedAntisymmetrizerIdentification --> InverseLiftLengthTriangularity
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
