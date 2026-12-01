# English–Lean correspondence

This map covers all 29 main endpoints inventoried from the English manuscript,
plus four shared prerequisites. All 33 have accepted endpoint reviews, native
compilation and standard-axiom checks, and final same-coordinator graph coverage.
The exact records are `state.json`, the compiler receipts and `proof-graph.json`.
The main statement uses the actual presentation-defined type-A Hecke algebra,
positive block sizes, a unit q and the unit block denominator. Its conclusion
is centrality of the specified element in the idempotent corner.

| English location | Mathematical role | Reviewed Lean endpoints |
|---|---|---|
| §1 | Parameters, presentation, symmetrizer and exact source lift | [HeckeStandardBasisMultiplication](../translations/HeckeStandardBasisMultiplication.json), [ParabolicSymmetrizer](../translations/ParabolicSymmetrizer.json), [ParabolicAntisymmetrizer](../translations/ParabolicAntisymmetrizer.json), [FusedAntisymmetrizerIdentification](../translations/FusedAntisymmetrizerIdentification.json), [BlockParameterUnits](../translations/BlockParameterUnits.json) |
| §2 | Eligible dots, typed curl, Mackey maps and evaluated components | [RegularInductionDotEvaluation](../translations/RegularInductionDotEvaluation.json), [TypedHeckeCurlEvaluation](../translations/TypedHeckeCurlEvaluation.json), [ClassicalParabolicMackeyDecomposition](../translations/ClassicalParabolicMackeyDecomposition.json), [ClosedMackeyComponentEvaluation](../translations/ClosedMackeyComponentEvaluation.json) |
| §3 | Central relative norm via the paired/fixed-coset calculation | [CentralRelativeNorm](../translations/CentralRelativeNorm.json), [RightCosetShuffleDichotomy](../translations/RightCosetShuffleDichotomy.json) |
| §4 | Count matrices, length additivity, collisions and inverse replacement | [ParabolicDoubleCosetMatrices](../translations/ParabolicDoubleCosetMatrices.json), [ParabolicLengthAdditiveDecomposition](../translations/ParabolicLengthAdditiveDecomposition.json), [MackeyCollisionCancellation](../translations/MackeyCollisionCancellation.json), [CollisionSimpleIntertwining](../translations/CollisionSimpleIntertwining.json), [HeckeInversionAntiAutomorphism](../translations/HeckeInversionAntiAutomorphism.json), [UniqueCollisionFreeDoubleCoset](../translations/UniqueCollisionFreeDoubleCoset.json), [InverseReplacementAfterSandwich](../translations/InverseReplacementAfterSandwich.json), [InverseLiftLengthTriangularity](../translations/InverseLiftLengthTriangularity.json) |
| §5 | Surviving intersection, weighted index and exact compression | [ExactParabolicCompression](../translations/ExactParabolicCompression.json), [SurvivingParabolicIntersection](../translations/SurvivingParabolicIntersection.json), [SurvivingNormSummand](../translations/SurvivingNormSummand.json), [ParabolicCurlPoincareIndex](../translations/ParabolicCurlPoincareIndex.json) |
| Theorem1.1 and §5 | Centrality in the actual corner; evaluated stacked-map commutation | [FullCentrality](../translations/FullCentrality.json), [EvaluatedStackedMapCommutation](../translations/EvaluatedStackedMapCommutation.json) |
| §6 | Classical subset sum and sandwich/compression formulas | [ClassicalCentralSubsetSum](../translations/ClassicalCentralSubsetSum.json), [ClassicalSubsetSandwich](../translations/ClassicalSubsetSandwich.json), [ClassicalParabolicCompression](../translations/ClassicalParabolicCompression.json) |
| §7 | One-dimensional ideal normalization and the explicit S2 example | [OneDimensionalIdealNormalization](../translations/OneDimensionalIdealNormalization.json) |

The four shared prerequisite endpoints are `TypeACoxeterPresentationAndLength`,
`ParabolicMinimalRepresentatives`, `ParabolicHeckeSubalgebra` and
`BalancedTensorUniversalProperty`. Their exact source choices are in `PROJECT.md`.
The generic unequal-parameter `ParabolicHeckeSubalgebra` endpoint has its own
compiled proof of the presentation, basis and parabolic embedding. It is not
substituted by an equal-parameter type-A statement.
See `../docs/lean/routing-notes.md`.

Owner proof reuse is concrete: the tensor endpoint is registered by direct
application of the owner’s unchanged tensor proof. The owner’s complete
parabolic orbit-table proof body and selected41-module diagram core are also
retained and compiled at the native pins. Their exact uses are recorded by the final native proof graph and
`OWNER_PROOF_REUSE.md`; imports alone are not claimed as logical dependencies. Source, artifact and axiom evidence is linked
from `FOUNDATIONS.md`.

The abstract’s mechanism corresponds to the central norm, collision and exact
compression endpoints. The factor is precisely `∏i [ki]q²`. The lift and inverse
endpoints distinguish the algebra inverse from the positive reversed lift.
The source-scoped submission concerns CP Conjecture9.3; it does not certify the
separate ideal-generation question summarized by the catalogue entry.
