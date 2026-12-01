# Actual reuse of the owner's Lean proofs

These uses occur in compiled proof bodies, beyond the shared imports.
The native proof graph and compiler receipts remain the authoritative record
of endpoint coverage. Source/artifact pins are linked in `FOUNDATIONS.md`.

| New endpoint | Owner declaration actually applied | Role |
|---|---|---|
| `BalancedTensorUniversalProperty` | `ModuleTensorUniversalProperty` | Direct application of the complete unchanged owner proof body. |
| `ParabolicDoubleCosetMatrices` | `ParabolicOrbitTableClassification` | Pair-table classification, connected to the reviewed double-coset quotient; new canonical-minimum and intersection connections are proved locally. |
| `RegularInductionDotEvaluation` | `OwnerReuse.owner_regular_dot_connection`, using `LanguageChecks.singleton_dot_basis`; `DotLabel.upDrawing_basis`; `DotLabel.upDrawing_compose` | Actual eligible source-1 dots, finite labels and ordered stacking, transported to the endpoint's group algebra. |
| `ClassicalParabolicMackeyDecomposition` | `Biset.Hom.sum_partition_projections`, `Biset.Hom.inclusion_projection`, `orthogonalDirectSum`, `orthogonalDirectSum_apply` | Generic coefficient-ring projector identities and the actual direct-sum map. |

The selected41-module diagram source closure was copied byte for byte and
compiled at the native pins. The orbit-table and tensor proof bodies were
also kept unchanged, with prepared imports. The orbit-table original was
an existing locally compiled owner result without a valid upstream Git HEAD;
its full source and native check are included here, with that boundary
recorded in `../provenance/local-owner-proof-boundary.json`.

The owner's Complex-only assembled curl/Mackey theorems and ordinary
subgroup-index theorems retain their stated limits. No Complex-only result
is silently treated as an all-ring theorem, and no ordinary index is used
as a replacement for the q-weighted Poincaré identity. The new Hecke norm,
collision, inverse and weighted-compression arguments have their own native
proof obligations and receipts.
