# Current owner directions

The owner clarified during this run:

1. The English proof must use Ian Xiao's string-diagram language wherever
   appropriate. The manuscript's typed curl, Mackey resolution and stacked
   map equalities have been reviewed with that requirement.
2. The entire project must be retained in one standalone WSL/GitHub repository,
   including the English LaTeX/PDF, Lean translations and verification,
   prepared for a source-scoped Left to Solve PR, following the organization
   of `Alphabeta-Math/wreath-mixed-hom-lean`.
3. **Lean kernel version does not matter provided compilation evidence is
   retained.** Do not spend effort backporting solely to match Lean 4.33.1.
   Verified earlier or other compatible Lean versions are acceptable evidence;
   check the exact connection needed to the endpoint.
4. **Use the owner's own Lean proofs whenever available.** Inspect the
   existing Mackey, Kronecker-parabolic, Foulkes-parabolic and related projects
   before reconstructing their results. Preserve exact hypotheses and provenance.

An especially useful compiled owner supplier is
`/home/lazyinspirit/Projects/kronecker-parabolic-lean/Proofs/ParabolicOrbitTableClassification.lean`:
the exact theorem `ParabolicOrbitTableClassification`, source SHA256
`374b5245148e142b791eb2024181291602a6489897c6968bc41e992285c5b394`,
has successful compilation and standard-axiom evidence in that project's
`evidence/ParabolicOrbitTableClassification-compile.json`.
Its workspace pins Lean `4.36.0-rc2`, Mathlib
`048fffa1dbcd080d3058fab41d8c188168595c22`, and TauCeti
`b2350004c40546f72a9ed4f47921b94b9517174e`.

That project's existing TauCeti checkout also contains the type-A Hecke
basis and parabolic/symmetrizer source modules and is pinned to Lean 4.36.
Its individual Hecke basis artifact has not yet been located or checked;
the presence of source alone is not compilation evidence.

Do not weaken the all-parameter centrality theorem to a conditional
interface or to the classical specialization. Source-scoped PR preparation
does not assert site acceptance or solve the separate kernel-generation
conjecture.

The native toolchain was changed before any translation/proof to match the existing Kronecker workspace (see evidence/toolchain-selection.json). Reuse of the owner's own proof code is explicitly authorized; absence of a published license must not be treated as an owner-permission blocker.

Prepared native reuse: `OwnerReuse/ParabolicOrbitTableClassification.lean` keeps the entire owner proof body unchanged and narrows its imports. It has compiled in this package. `verification/HeckeFoundationAudit.lean` checks the compiled actual type-A Hecke foundations; evidence is in `evidence/hecke-foundations/`. These are suppliers, not main theorem credit.

Additional checked source adaptation: `Supplementary/PermParabolic.lean` imports the existing TauCeti base and supplies `TauCeti.isMinimalCosetRep_blockParabolicSet_iff`, `TauCeti.eq_of_isMinimalCosetRep_blockParabolicSet`, the two-block parabolic identification and length additivity. Eight declarations compiled/audited at the native 4.36 pins. The source is f6a70c1b68fb4b512b07b51ae3725c4785d8a768 with one necessary same-revision helper adapted through public API. See provenance/supplementary-parabolic.json and evidence/supplementary-perm-parabolic-axioms.log. It is imported by the prepared OwnerReuse module, so these declarations are available through the configured global imports. Do not reconstruct these shuffle facts when their exact hypotheses apply. This is supplementary evidence, not native endpoint proof credit.

Exact owner match: `OwnerReuse/ModuleTensorUniversalProperty.lean` reuses the whole existing Mackey theorem body unchanged with narrowed imports. It compiles at native pins, and `verification/OwnerTensorConnection.lean` proves the exact reviewed `BalancedTensorUniversalProperty` type via `exact ModuleTensorUniversalProperty`, with standard axioms only. The prepared global OwnerReuse module imports this supplier. The exact connection is queued for native intake after Step3; do not reconstruct this endpoint. See provenance/owner-tensor-reuse.json and provenance/owner-tensor-connection-request.json.

The supervisor's precise supplier and generality notes for native routing are in `docs/lean/routing-notes.md`. In particular, an actual type-A basis result alone is not a proof of the portal's generic universal-Coxeter prerequisite. Verify the exact generic supplier/connection without weakening any manuscript endpoint.
