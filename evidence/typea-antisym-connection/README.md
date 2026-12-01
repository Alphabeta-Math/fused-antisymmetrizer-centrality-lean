# Exact type-A antisymmetrizer connection

**Complete scratch connection, compiled and axiom checked; no native workflow credit assigned.**

`ExactConnection.lean` proves `AntisymExactConnection` with the reviewed type copied verbatim from `translations/ParabolicAntisymmetrizer.json`. It retains every coefficient-ring, q-unit, positive-block, r=N+1 and Q_P-unit assumption and uses the actual `TauCeti.TypeAHeckeAlgebra R q m`. The standalone native-compatible proof body is `proof-expression.lean`; `reviewed-type.txt` retains the exact type. No universal Laurent/Coxeter model, unproved interface field, or new hypothesis appears.

## Kernel evidence

`receipt.json` records exact command, native toolchain, exit code 0, source/type/proof/artifact digests and source-file hashes. The preserved successful log is `artifact-compile.log`, and `ExactConnection.olean` is the compiled artifact. The command used the native project environment, the shared compile flock `/run/user/1000/leanworkflow-db657b240849bf78.compile.lock`, one Lean thread, and an explicit scratch root. The audit reports only:

`[propext, Classical.choice, Quot.sound]`.

The initial source check also passed (`exact-compile.log`). A first attempt to save an olean omitted Lean's explicit scratch-root option; Lean rejected the external input path before proof checking. That invocation is retained as `artifact-root-rejection.{json,log}`; the corrected command is the successful receipt. No project/state/source-library file was edited, no upstream module rebuilt, and no native workflow command launched.

## Minimal mathematical connection

1. Prove I⊆J from `i+1<r ⇒ i<r`.
2. Verify the weight `-q⁻¹` satisfies `a²=(q-q⁻¹)a+1` using the unit laws.
3. Apply the existing type-A `T_mul_parabolicEigenSum` and `parabolicEigenSum_mul_T` directly for both generator eigenrelations.
4. Apply `parabolicEigenSum_mem_parabolic` for membership in H_I, and `parabolic_mono` for membership in H_J.
5. To commute with H_J, use the existing `Algebra.commute_of_mem_adjoin_of_forall_mem_commute`. For a J-generator in I, the two eigenrelations give commutation. A J-generator outside I has index j≥r. Every i∈I satisfies i+2≤j, so `commute_T` gives distant-generator commutation. Apply the same adjoin theorem to H_I, which contains the antisymmetrizer, then take symmetry.

The local arithmetic uses `omega`; there is no sum reimplementation, second PBW proof, explicit enumeration, or imported unproved centrality theorem. The proof happens not to need the positive-block or Q_P-unit assumptions, but they remain in the exact checked endpoint.

## Exact existing suppliers

Paths below are relative to the native project's `.lake/packages` and were read directly; SHA-256 bindings are in the receipt.

- `TauCeti/TauCeti/Algebra/TypeAHeckeAlgebra/Symmetrizer/Basic.lean:132`: `T_mul_parabolicEigenSum`.
- Same file `:153`: `parabolicEigenSum_mul_T`.
- Same file `:62`: `parabolicEigenSum_mem_parabolic`.
- `TauCeti/TauCeti/Algebra/TypeAHeckeAlgebra/Parabolic/Basic.lean:97`: `parabolic_mono`; its actual parabolic definition is `Algebra.adjoin R (T q '' J)` at `:83`.
- `TauCeti/TauCeti/Algebra/TypeAHeckeAlgebra/Finite.lean:186`: `commute_T` for index gap at least two.
- `TauCeti/TauCeti/GroupTheory/SpecificGroups/Braid/Basic.lean:219,:222`: the explicit `strand`, `strandSucc` definitions used by the index arithmetic.
- `mathlib/Mathlib/Algebra/Algebra/Subalgebra/Lattice.lean:776`: `Algebra.commute_of_mem_adjoin_of_forall_mem_commute`.
- Native imported Coxeter system: `TauCeti.GroupTheory.Perm.Coxeter`, exactly `TauCeti.permCoxeterSystem m` as in the reviewed endpoint.

`OWNER-DIRECTION.md` was read. These concrete compiled TauCeti APIs were already prepared through the owner's matching native workspace. The owner tensor, Mackey and finite-table proofs are unrelated to this narrow Hecke endpoint and have not been reconstructed or replaced.

## Native intake boundary

The official driver can intake `proof-expression.lean` against the unchanged reviewed endpoint and record the direct concrete dependencies. This scratch check does not mark that item proved, change any prerequisites, or assign native credit. It does show that this endpoint does not mathematically depend on completion of the unrelated universal unequal-parameter `ParabolicHeckeSubalgebra` item.
