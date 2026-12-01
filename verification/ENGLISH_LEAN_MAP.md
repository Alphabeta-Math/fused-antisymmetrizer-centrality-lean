# English–Lean correspondence

The first table covers all 29 main endpoints inventoried from the historical
centrality-only manuscript, plus four shared prerequisites. All33 retain their
accepted endpoint reviews, native compilation and standard-axiom checks. Their
completed graph evidence is preserved in [the immutable baseline](../provenance/centrality-baseline/proof-graph.json).
The combined manuscript adds the ten endpoints mapped below; its final native graph
verification has passed. The standalone replay has passed. Current proof credit is in state.json and the
individual compiler receipts.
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
That historical centrality-only submission preparation concerns CP Conjecture9.3.
The current target is the original CP Conjecture9.2 ideal-generation question;
its PR remains withheld until the full statement and required verification close.


## Combined manuscript: original kernel-generation target

The following status is a checkpoint after all ten additional endpoints compiled.
Each listed compiled endpoint has a successful native build, a matching retained
artifact hash and a recursive audit containing only propext, Classical.choice
and Quot.sound. All ten translations passed two independent endpoint reviews.
The full theorem and final combined native proof graph have passed; the standalone replay has passed.

| Combined English location | Lean endpoint | Native proof status |
|---|---|---|
| §7.1, equation (11), p.7 | [HeckeCanonicalTraceDuality](../FusedCentrality/HeckeCanonicalTraceDuality.lean) | Compiled and axiom-checked |
| §7.1, trace-weight argument, pp.7–8 | [SplitSymmetricTraceWeights](../FusedCentrality/SplitSymmetricTraceWeights.lean) | Compiled and axiom-checked |
| Lemma7.1, p.8 | [MatrixUnitHigmanTrace](../FusedCentrality/MatrixUnitHigmanTrace.lean) | Compiled and axiom-checked |
| Lemma7.2, p.8 | [RelativeNormCharacterFormula](../FusedCentrality/RelativeNormCharacterFormula.lean) | Compiled and axiom-checked |
| §7.2, sign normalization before equation (12), p.9 | [SignSchurNormalization](../FusedCentrality/SignSchurNormalization.lean) | Compiled and axiom-checked |
| Lemma7.3, p.9 | [FirstColumnSignRestriction](../FusedCentrality/FirstColumnSignRestriction.lean) | Compiled and axiom-checked |
| Proposition7.4, p.9 | [MinimalKernelSpectrum](../FusedCentrality/MinimalKernelSpectrum.lean) | Compiled and axiom-checked |
| Theorem7.5, pp.9–10 | [MinimalKernelGeneration](../FusedCentrality/MinimalKernelGeneration.lean) | Compiled and axiom-checked |
| Lemma7.6, pp.10–11 | [SortedHorizontalStripPredecessor](../FusedCentrality/SortedHorizontalStripPredecessor.lean) | Compiled and axiom-checked |
| Theorem1.2, p.2; final proof, p.11 | [FullKernelGeneration](../FusedCentrality/FullKernelGeneration.lean) | Compiled and axiom-checked |

Proof-method correspondence is explicit. The trace-weight and Higman endpoints
follow the matrix-unit expansion and trace-dual evaluation. The latter reuses
the two previously checked MatrixCasimir proof bodies unchanged, preserving
revision, source hash and attribution in comments and the external-source ledger.
Canonical trace duality uses the exact compiled canonical-trace declarations;
its new disjoint-block calculation checks the PBW lifts and tensor trace directly.
The predecessor proof follows the manuscript's greedy construction and corrected
plateau transfer. It also exports SortedStrip.greedy for the later visibility
argument; this helper is not another main target.

First-column restriction emulates the manuscript's seminormal-coordinate and
column-deletion proof. Its local implementation identifies the common sign
coordinates using the compiled additive Murphy recursion and diagonal action,
instead of iterating one-box restriction and irreducibility. This avoids building
intermediate slice isomorphisms and remains valid at q²=1. The essential reduction
is unchanged: sign vectors are supported exactly on tableaux whose first r labels
fill the first column; deleting that column preserves the tail axial distances
and yields the actual intertwiner. The source comments at sign_murphy and
tail_intertwines, and the external-source ledger, record the adaptation and
suppliers. The continuing coordinator has verified the actual compiled links in the final graph.

The spectrum proof supplies the concrete row bound through an injective
parabolic-permutation-module/word intertwiner, rather than assuming a block
classification. Its public MinimalSpectrum.wordMap, wordMap_intertwines,
range_wordMap, prefix_annihilates_words and corner_height declarations are
available for the remaining kernel proofs. Its scalar computation uses the
compiled first-column equivalence, sign normalization and exact parabolic
compression. The main theorem and these reusable word/height helpers passed
recursive audits with only the three permitted standard axioms.

The base ideal-generation proof follows Theorem7.5 by assembling the inverse
nonzero block scalars into an ambient central element and compressing it into
the corner. It proves and exports MinimalGeneration.jimbo_eq_zero_iff for the
actual word representation at arbitrary strand and colour counts. This supplies
the concrete height cutoff rather than leaving a Schur–Weyl hypothesis. It
directly reuses checked private declarations via open private: block_poincare
from ParabolicSymmetrizer and cast_a/matrix_rho from MinimalKernelSpectrum.
These earlier proof bodies are not rewritten. The full tower theorem has also compiled;
the combined final graph has passed and standalone replay has passed.

Full kernel generation follows the manuscript's support-and-predecessor
argument. The formal proof derives dominance by ordinary prefix restriction
and the already checked word-module row bound, then constructs the positive
horizontal-strip injections directly. It does not package the unnecessary
negative or multiplicity-one branches of q-Pieri. This formal decomposition
uses available checked suppliers while preserving the essential English
reductions and original scope. The positive injection is the manuscript's
explicit quantum-integer weight product; the concrete projector concatenation,
base connection, sorted path and actual action are proved. Higher included
generators need not be scalar, so the final ideal argument uses compressed
matrix units with nonzero support. The quotient isomorphism is induced by the
actual action, as in the reviewed endpoint. Final native graph verification has passed; standalone replay has passed and is recorded separately.
