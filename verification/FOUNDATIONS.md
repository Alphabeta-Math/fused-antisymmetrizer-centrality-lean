# Checked suppliers and replay

The native pins are Lean 4.36.0-rc2, mathlib
`048fffa1dbcd080d3058fab41d8c188168595c22` and Tau Ceti
`b2350004c40546f72a9ed4f47921b94b9517174e`.

The actual type-A Hecke algebra basis, parabolic coset decompositions and
symmetrizer modules have a 33-module source/artifact inventory in
[`closure.json`](../evidence/hecke-foundations/closure.json). Fourteen missing
modules were compiled here; the other modules reused the owner's matching
cache. A direct import/type/axiom audit checked sixteen named declarations.
The archive retains their exact sources and compiled artifacts, including
sidecars, with its digest in the
[receipt](../evidence/hecke-foundations/receipt.json).

The owner's complete `ParabolicOrbitTableClassification` proof was reused
with narrower imports. Its declarations and proof body are unchanged from
the existing Kronecker project. This adapted module compiled, and its axiom
audit reports only `propext`, `Classical.choice` and `Quot.sound`. Compare the
[reuse receipt](../evidence/owner-table-reuse-receipt.json),
[source](../OwnerReuse/ParabolicOrbitTableClassification.lean),
[compiler log](../evidence/owner-table-reuse-build.log) and
[axiom log](../evidence/owner-table-reuse-axioms.log).

In a fresh checkout, install elan, run `lake update` and `lake exe cache get`,
then `scripts/verify-foundations.sh`. Only the selected import closure is
required. The local working cache uses private build outputs and read-only
links to existing sources; these machine-specific cache links are excluded
from Git. The pinned Lake dependencies and saved sources supply reproduction.

These checks establish suppliers. They do not establish the centrality
endpoint or replace its native translation reviews, proof compilation and
coordinator connection checks.

Eight additional shuffle/parabolic declarations are supplied by `Supplementary/PermParabolic.lean` and checked in `verification/SupplementaryParabolicAudit.lean`. Their precise adaptation, original revision, native pins, source and artifact hashes are in `provenance/supplementary-parabolic.json`. The prepared owner module imports this checked extension; its original proof body remains unchanged. The earlier imports-only receipt is retained separately. Both compiled supplier modules are retained in `evidence/owner-reuse-compiled.tar.gz`.

The owner’s `ModuleTensorUniversalProperty` proof body is also reused unchanged. `verification/OwnerTensorConnection.lean` proves the exact reviewed tensor endpoint by direct application, with standard axioms. The native tensor endpoint directly applies this proof and is registered proved. See `provenance/owner-tensor-reuse.json`; the module and artifact are included in the supplier archive.

The selected **41-module owner diagram core** is now vendored byte for byte and compiled at native pins. See `provenance/owner-mackey-core.json`, the build/audit evidence under `evidence/owner-mackey-core/`, and `verification/OwnerMackeyCoreAudit.lean`. The prepared imports expose the actual generic dot/scoped-drawing and Mackey linearization declarations; no mixed-mathlib oleans are used. The source-1 bridge directly applies the owner’s singleton-dot theorem.

The native workflow has now compiled and registered `BalancedTensorUniversalProperty` by direct application of the reused owner theorem. `evidence/BalancedTensorUniversalProperty-compile.json` reports build and axiom-audit exit codes0 and only the standard axioms. This closes that exact prerequisite, not the centrality theorem.
