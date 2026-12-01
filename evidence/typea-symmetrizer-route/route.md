# Concrete type-A route for `ParabolicSymmetrizer`

Read the exact accepted `translations/ParabolicSymmetrizer.json`, the current compiled native matrix proof, the reused owner table proof, `Supplementary/PermParabolic.lean`, and the relevant pinned TauCeti source. No project/state edits, new agents, or native proof-credit request. All scratch files are in this directory. The broad unequal-parameter prerequisite is unnecessary for this **concrete** endpoint; no claim is made that it is thereby proved or replaceable elsewhere.

## Outcome

Use the actual native `TauCeti.TypeAHeckeAlgebra.parabolicEigenSum` for the standard parabolic defined by the internal adjacent swaps of the ordered consecutive blocks. The native eigenaction and quasi-idempotence APIs already have exactly the endpoint's `[CommRing R]`, `q : Units R` generality. The remaining substantive connection is the finite-family block length sum; it can be proved locally by connecting the owner's existing fiber-product equivalence to the compiled binary `finSumPerm` length theorem. No semisimplicity, nonzero ring, field, or generic-parameter assumption is required.

Two useful local connections were compiled and retained:

- `FiberParabolic.lean`: `monotone_fiber_eq_standard_parabolic`.
- `TwoBlockPoincare.lean`: `two_block_poincare`, a commutative-semiring identity including zero-sized blocks.

Both final commands exited 0, and each axiom audit lists only `propext`, `Classical.choice`, `Quot.sound`. The compilation commands used `flock /run/user/1000/leanworkflow-db657b240849bf78.compile.lock lake env lean -j1 -R /tmp/fused-centrality-classical/typea-symmetrizer-route -o ...`; no controller lock was touched and no upstream build was run. Logs and oleans remain here. `Check.lean` also successfully checks the actual imported APIs, the interval-product reindexing, and the endpoint's corner-unit assertion. Hashes are in `hashes.json`.

Pins: native Lean `4.36.0-rc2`; mathlib `048fffa1dbcd080d3058fab41d8c188168595c22`; TauCeti `b2350004c40546f72a9ed4f47921b94b9517174e`. The supplementary binary parabolic/length source is the already prepared adaptation recorded in `provenance/supplementary-parabolic.json`; do not silently attribute that later result to the older TauCeti base revision.

## 1. Identify the exact subgroup

Keep the translation's exact definitions

```
m := ∑ i, k i
coordinates := (finSigmaFinEquiv (n := k)).symm
block x := (coordinates x).1
P := TauCeti.fiberSubgroup block
I := {i : Fin (m-1) | block (strand i) = block (strandSucc i)}.
```

The compiled scratch theorem states, for **any monotone coloring** `f : Fin n → ι` into a linear order,

```
(permCoxeterSystem n).parabolic
  {i | f (strand i) = f (strandSucc i)} = fiberSubgroup f.
```

It uses only `parabolic_le_iff`, `swap_mem_fiberSubgroup`, existence of a right descent, the native type-A descent criterion, and induction on length. If a fiber-preserving permutation descends at an adjacent pair, monotonicity forces the colors of that pair to agree. Removing that descent stays in the fiber subgroup and decreases length. The supplied proof is complete; this is an ordinary local helper, not a proposed new plan prerequisite.

For `block`, monotonicity is **already proved** as the private helper `FusedDoubleCoset.block_mono` in the current `FusedCentrality/ParabolicDoubleCosetMatrices.lean`. It follows directly from `TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff`. Reuse that exact small body locally or expose an appropriate connection through the native author; it is private and cannot be imported by its displayed public-style name. Do not reconstruct the matrix classification.

The simple-generator hypothesis in the endpoint is `cs.simple i ∈ P`. Its equivalence with `i∈I` is immediate from

- `TauCeti.permCoxeterSystem_simple`;
- `TauCeti.BraidGroup.transposition_eq_swap`;
- `TauCeti.mem_fiberSubgroup`, evaluated at `strand i`;
- `TauCeti.BraidGroup.transposition_apply_strand`;
- `TauCeti.swap_mem_fiberSubgroup` for the reverse implication.

No subgroup equivalence with a universal unequal-parameter presentation is needed.

## 2. Keep the owner's fiber-product equivalence

Use the **existing**

```
TauCeti.fiberSubgroupMulEquivPiPerm block :
  P ≃* ∀ i, Equiv.Perm {x : Fin m // block x = i}.
```

This is explicitly used by the unchanged owner `ParabolicOrbitTableClassification` proof. Do not rebuild it from permutation functions. Transport its fibers through the canonical coordinate equivalences

```
e_i : {x : Fin m // block x = i} ≃ Fin (k i),
```

obtained by the restriction of `(finSigmaFinEquiv (n:=k)).symm` followed by `Equiv.sigmaSubtype i`. The owner's `parabolicBlock_count` already uses this exact fiber equivalence to compute cardinalities; the target matrix proof uses the same coordinate system and offset.

Compose with `MulEquiv.piCongrRight (fun i => (e_i).permCongrHom)` to obtain

```
E : P ≃* ∀ i, Equiv.Perm (Fin (k i)).
```

The native exact component/action bridges are:

- `fiberSubgroupMulEquivPiPerm_apply_coe`;
- `fiberSubgroupMulEquivPiPerm_symm_apply`;
- `fiberSubgroupMulEquivPiPerm_trans_piCongrRight_apply`;
- `fiberSubgroupMulEquivPiPerm_trans_piCongrRight_symm_apply`.

The last one spells out the assembled permutation pointwise. This is the smallest useful bridge to the canonical block action.

**Do not use an arbitrary equivalence of fibers for lengths.** A group isomorphism alone does not preserve Coxeter length. These fibers are consecutive intervals and the e_i above record their increasing offsets. The matrix proof's private `offset_mono` proves precisely that increasing-coordinate fact if needed.

## 3. Remaining substantive local connection: the many-block length split

Prove the explicit formula

```
∀ p : P,
  (permCoxeterSystem m).length p.val =
    ∑ i, (permCoxeterSystem (k i)).length (E p i).
```

Shortest available supplier route: split the first block from the remaining family and induct on the number of blocks. The inverse component formula just listed identifies the assembled permutation with the iterated consecutive sum of permutations. Then apply the already compiled

```
Equiv.Perm.permCoxeterSystem_length_finSumPerm σ τ
```

from `Supplementary/PermParabolic.lean:157`, at each split. The existing binary block APIs are

- `Equiv.Perm.finSumPermEquivRange`;
- `Equiv.Perm.coe_finSumPermEquivRange`;
- `Equiv.Perm.finSumPermEquivRange_symm_mk`;
- `Equiv.Perm.finSumPerm_finSumPermEquivRange_symm`;
- `Equiv.Perm.finSumPerm_apply_castAdd` and `.finSumPerm_apply_natAdd`.

The exact missing bookkeeping is the compatibility of `finSigmaFinEquiv` for `k : Fin (s+1) → Nat` with the decomposition into `k 0` followed by the tail, and the corresponding `Fin.sum_univ_succ` carrier cast. State that compatibility by its **point action** and prove it with `finSigmaFinEquiv_apply`; do not unfold opaque imported homomorphisms. It connects the already supplied owner E with binary `finSumPerm`. This is not a new mathematical prerequisite or an extra assumption in the main endpoint.

Alternatively count inversions using `TauCeti.permCoxeterSystem_length_eq_card_inversion`: different ordered blocks contribute no inversions and same-block pairs match the component inversions. This avoids the recursive carrier casts but creates a finite-pair reindexing. The binary supplier route is likely shorter given the existing prepared imports.

As a checked base connection, `two_block_poincare` proves exactly

```
Σ p : range(finSumPermHom a b), x ^ length p.val
 = (∏ d∈Icc 1 a, Σ j∈range d, x^j)
 * (∏ d∈Icc 1 b, Σ j∈range d, x^j)
```

using the existing range equivalence, length additivity and native Poincaré formula. Its source illustrates the exact sum orientation and avoids guessing import names.

## 4. Normalize the full P-sum

After the length split, apply `E.toEquiv.sum_comp`, `pow_sum` and

```
Fintype.prod_sum
TauCeti.sum_pow_permCoxeterSystem_length (x : R) (n : Nat).
```

The latter is imported from `TauCeti.GroupTheory.Perm.Poincare`, already compiled at native pins and successfully axiom-checked in `check.log`. Its exact ring scope is `[CommSemiring R]` and its conclusion is

```
Σ σ : Perm(Fin n), x ^ length σ
  = ∏ d∈Icc 1 n, Σ j∈range d, x^j.
```

Set `x=(q:R)^2`. The local `icc_to_range` in `Check.lean` compiles the conversion

```
∏ d∈Icc 1 n, f d = ∏ j∈range n, f(j+1)
```

using `Finset.prod_Icc_succ_top` and `Finset.prod_range_succ`. Finally `pow_mul`, together with commutativity of natural multiplication, identifies `(q^2)^length` with `q^(2*length)`. This gives the exact accepted translation's

```
Σ p:P, (q:R)^(2*length p.val) = QP.
```

This identity holds before imposing `IsUnit QP`, so it remains valid in rings with zero divisors and at root-of-unity parameters. Only the final division uses the translation's existing `hQP`.

## 5. Apply the native eigen-sum and idempotence results

All the following are in `TauCeti.TypeAHeckeAlgebra`, imported from the already compiled `Symmetrizer.Basic` (through `Symmetrizer.Normalization`):

1. `parabolicEigenSum_eq_sum`: lets the actual subtype sum use any `Fintype` enumeration, matching the translation's explicit `Fintype.ofFinite P`.
2. `T_mul_parabolicEigenSum cs I ha hi` and `parabolicEigenSum_mul_T cs I ha hi`: left/right simple-generator eigenactions.
3. `Tw_mul_parabolicEigenSum cs I ha hp` and `parabolicEigenSum_mul_Tw cs I ha hp`: the exact stronger eigenactions for **every** p∈P requested by the endpoint.
4. `parabolicEigenSum_mul_self cs I ha`: quasi-idempotence with scalar `Σ p, q^(2*length p)`.
5. `isIdempotentElem_smul_parabolicEigenSum cs I ha h`: idempotence after division by that unit scalar.

Use `a=(q:R)` and `ha` by `simp [sub_mul]`. Rewrite the subgroup via Step 1 and the normalization sum via Step 4; the normalized element is then exactly the accepted e. Scalar-multiplication compatibility gives the two eigenaction clauses; no new pairing proof is needed. Proof irrelevance handles witnesses of the same `IsUnit` proposition after rewriting; if a dependent normalization gets stuck, compare the unit values rather than changing the endpoint.

The final corner assertion requires `Mathlib.RingTheory.Idempotents`, and is **rfl** once `he : IsIdempotentElem e` is supplied:

```
(Subtype.val (1 : IsIdempotentElem.Corner he) : H) = e.
```

This exact example compiles in `Check.lean`.

## Empty/degenerate cases and scope

- The accepted endpoint assumes r≥2 and every k_i>0. Keep these assumptions unchanged.
- The proposed local helpers can support k_i=0, so induction can use an empty tail without extra hypotheses: `Perm(Fin 0)` is trivial and its Poincaré product is 1. This is a helper generality observation, not permission to weaken the endpoint.
- If every k_i=1 (m=r), then P is trivial, I is empty, the length sum and QP are both 1. No complementary-block nonemptiness assumption is introduced anywhere.
- `R` need not be nontrivial and no denominator is cancelled without `IsUnit QP`. Native APIs already match this scope.
- `parabolicEigenSum_univ_q_mul_self` handles a **single full symmetric group**, not the arbitrary many-block subgroup. It is useful as a check or binary building block, but it is not a substitute for the exact P-length product connection.

## Smallest outstanding connection inventory

The subgroup identification itself is now a compiled scratch helper. Native intake would still need:

1. Copy/reuse the current matrix proof's small private block-monotonicity argument, then instantiate the compiled helper.
2. Define the canonical transported owner fiber equivalence E and prove its compatibility with the iterated `finSumPerm` action; derive the many-block length split using the existing binary length theorem.
3. Reindex finite sums/products to obtain QP, and apply the existing eigen-sum/idempotence APIs to the exact accepted e.

These are local formal connections under existing endpoint assumptions. The report does not claim the native `ParabolicSymmetrizer` endpoint has been authored, compiled, credited or changed. Its full all-ring scope is preserved.
