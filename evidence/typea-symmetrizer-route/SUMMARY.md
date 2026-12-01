# Supplemental exact type-A connections

No native assignment, source/state edit, upstream rebuild, or endpoint-credit request was made. The active native symmetrizer author can use these connections independently of the broader prerequisite. All-ring scope is preserved.

**Compiled helper:** `FiberParabolic.lean` exports

```
monotone_fiber_eq_standard_parabolic
```

For any monotone coloring `f : Fin n → ι` into a linear order, it proves

```
(permCoxeterSystem n).parabolic
  {i | f (strand i) = f (strandSucc i)} = fiberSubgroup f.
```

The proof uses the existing public adjacent-descent API and induction on length. Its `.olean` and `fiber.log` are retained. Final compilation exited 0, standard axioms only. To instantiate it, reuse the small **private** `FusedDoubleCoset.block_mono` body from the already compiled native matrix proof; no matrix reconstruction is needed.

**Existing owner product supplier:** `TauCeti.fiberSubgroupMulEquivPiPerm block`, already used by the unchanged owner table proof, identifies P with permutations of its fibers. Transport those fibers to `Fin(k i)` using the canonical `finSigmaFinEquiv` coordinates. Its exported `fiberSubgroupMulEquivPiPerm_trans_piCongrRight_symm_apply` gives the exact assembled point action.

**Remaining useful local connection:** identify that canonical action with iterated `Equiv.Perm.finSumPerm`, then induct using the already compiled supplementary `Equiv.Perm.permCoxeterSystem_length_finSumPerm`. This gives `length p = Σ_i length(component_i p)`. A fiber group isomorphism alone does not prove length compatibility; canonical increasing coordinates matter.

**Checked binary formula:** `TwoBlockPoincare.lean` proves the length sum on `range(finSumPermHom a b)` factors into the two q-factorials, over `[CommSemiring R]`, including a=0 or b=0. `.olean` and `twoblock.log` retained; exit 0, standard axioms only.

**Finish with existing native APIs:** `sum_pow_permCoxeterSystem_length`, `Fintype.prod_sum`, and the local checked `icc_to_range` yield the exact QP. Native `parabolicEigenSum_eq_sum`, `T_mul_parabolicEigenSum`, `parabolicEigenSum_mul_T`, `Tw_mul_parabolicEigenSum`, `parabolicEigenSum_mul_Tw`, and `isIdempotentElem_smul_parabolicEigenSum` then give the accepted all-ring clauses. Use a=q, `ha` by `simp [sub_mul]`. The corner-unit conclusion is rfl after importing `Mathlib.RingTheory.Idempotents`.

The scratch checks used the native compilation flock `/run/user/1000/leanworkflow-db657b240849bf78.compile.lock`; the controller lock was untouched. Pins: Lean 4.36.0-rc2; mathlib 048fffa1dbcd080d3058fab41d8c188168595c22; TauCeti b2350004c40546f72a9ed4f47921b94b9517174e, with the existing supplementary later-revision length theorem. `hashes.json` binds sources, logs and artifacts. `route.md` retains fuller API/signature and empty-block details. No full symmetrizer proof was duplicated.
