import Mathlib.RingTheory.Idempotents
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.HeckeStandardBasisMultiplication
import FusedCentrality.BlockParameterUnits
import FusedCentrality.ParabolicHeckeSubalgebra
namespace ParabolicSymmetrizerLocal

open TauCeti TauCeti.BraidGroup
open scoped BigOperators

private abbrev block {r : ℕ} (k : Fin r → ℕ) (x : Fin (∑ i, k i)) : Fin r :=
  ((finSigmaFinEquiv (n := k)).symm x).1

private theorem block_monotone {r : ℕ} (k : Fin r → ℕ) : Monotone (block k) := by
  intro x y hxy
  by_contra! hyx
  have h := finSigmaFinEquiv_lt_finSigmaFinEquiv_iff.mpr
    (Or.inl hyx : ((finSigmaFinEquiv (n := k)).symm y).1 <
      ((finSigmaFinEquiv (n := k)).symm x).1 ∨ _)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h.not_ge hxy

private theorem block_parabolic {r : ℕ} (k : Fin r → ℕ) :
    let m := ∑ i, k i
    let cs := permCoxeterSystem m
    cs.parabolic {i | block k (strand i) = block k (strandSucc i)} =
      fiberSubgroup (block k) := by
  intro m cs
  let J : Set (Fin (m - 1)) := {i | block k (strand i) = block k (strandSucc i)}
  let P := fiberSubgroup (block k)
  have simple_mem (i : Fin (m - 1)) (hi : i ∈ J) : cs.simple i ∈ P := by
    change (permCoxeterSystem m).simple i ∈ _
    rw [permCoxeterSystem_simple, transposition_eq_swap]
    exact swap_mem_fiberSubgroup hi
  refine le_antisymm ?_ ?_
  · exact (Subgroup.closure_le P).mpr (by rintro _ ⟨i, hi, rfl⟩; exact simple_mem i hi)
  · intro w hw
    induction hlen : cs.length w using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      by_cases h1 : w = 1
      · rw [h1]
        exact Subgroup.one_mem _
      obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
      have hrev := isRightDescent_permCoxeterSystem_iff.mp hi
      have hle := block_monotone k hrev.le
      have hw' := mem_fiberSubgroup.mp hw
      rw [hw' (strandSucc i), hw' (strand i)] at hle
      have hj : i ∈ J := le_antisymm (block_monotone k
        (show strand i ≤ strandSucc i from Fin.le_def.mpr (by simp))) hle
      have hlt : cs.length (w * cs.simple i) < n := hlen ▸ hi
      have hmem := ih _ hlt (P.mul_mem hw (simple_mem i hj)) rfl
      rw [← cs.simple_mul_simple_cancel_right (w := w) i]
      exact (cs.parabolic J).mul_mem hmem (cs.simple_mem_parabolic hj)

private def blockPoint {r : ℕ} (k : Fin r → ℕ) (i : Fin r) :
    Fin (k i) ≃ {x // block k x = i} where
  toFun a := ⟨finSigmaFinEquiv ⟨i, a⟩, by simp [block]⟩
  invFun x := Fin.cast (congrArg k x.2) ((finSigmaFinEquiv (n := k)).symm x.1).2
  left_inv a := by
    apply Fin.ext
    change (Fin.cast _ ((finSigmaFinEquiv (n := k)).symm (finSigmaFinEquiv ⟨i, a⟩)).2).val = a.val
    exact congrArg (fun z : (j : Fin r) × Fin (k j) => z.2.val)
      ((finSigmaFinEquiv (n := k)).symm_apply_apply ⟨i, a⟩)
  right_inv x := by
    rcases x with ⟨x, hx⟩
    obtain ⟨⟨j, a⟩, rfl⟩ := (finSigmaFinEquiv (n := k)).surjective x
    have hji : j = i := by simpa [block] using hx
    subst j
    apply Subtype.ext
    change finSigmaFinEquiv ⟨i, Fin.cast (congrArg k hx)
      ((finSigmaFinEquiv (n := k)).symm (finSigmaFinEquiv ⟨i, a⟩)).2⟩ = _
    apply congrArg (fun b : Fin (k i) => finSigmaFinEquiv ⟨i, b⟩)
    apply Fin.ext
    exact congrArg (fun z : (j : Fin r) × Fin (k j) => z.2.val)
      ((finSigmaFinEquiv (n := k)).symm_apply_apply ⟨i, a⟩)

private theorem blockPoint_lt {r : ℕ} (k : Fin r → ℕ) (i : Fin r) (a b : Fin (k i)) :
    (blockPoint k i a).1 < (blockPoint k i b).1 ↔ a < b := by
  change finSigmaFinEquiv (n := k) ⟨i, a⟩ < finSigmaFinEquiv (n := k) ⟨i, b⟩ ↔ _
  simp only [Fin.lt_def, finSigmaFinEquiv_apply, Nat.add_lt_add_iff_left]

private noncomputable def blockPerms {r : ℕ} (k : Fin r → ℕ) :
    fiberSubgroup (block k) ≃* ∀ i, Equiv.Perm (Fin (k i)) :=
  (fiberSubgroupMulEquivPiPerm (block k)).trans
    (MulEquiv.piCongrRight fun i => (blockPoint k i).symm.permCongrHom)

private theorem blockPerms_apply {r : ℕ} (k : Fin r → ℕ)
    (w : fiberSubgroup (block k)) (i : Fin r) (a : Fin (k i)) :
    (blockPoint k i (blockPerms k w i a)).1 = (w : Equiv.Perm _) (blockPoint k i a).1 := by
  have h := fiberSubgroupMulEquivPiPerm_trans_piCongrRight_apply
    (block k) (fun j => (blockPoint k j).symm) w i (blockPoint k i a)
  change blockPerms k w i ((blockPoint k i).symm (blockPoint k i a)) = _ at h
  rw [Equiv.symm_apply_apply] at h
  rw [h, Equiv.apply_symm_apply]


-- An inversion has both positions in one block. Transport the two inequalities
-- through the increasing enumeration of that block and count the fibers.
private theorem length_eq_sum_blocks {r : ℕ} (k : Fin r → ℕ)
    (w : fiberSubgroup (block k)) :
    (permCoxeterSystem (∑ i, k i)).length (w : Equiv.Perm _) =
      ∑ i, (permCoxeterSystem (k i)).length (blockPerms k w i) := by
  classical
  let m := ∑ i, k i
  let σ : Equiv.Perm (Fin m) := w
  let invs := Finset.univ.filter
    (fun p : Fin m × Fin m => p.1 < p.2 ∧ σ p.2 < σ p.1)
  have hcard : invs.card =
      ∑ i : Fin r, (invs.filter fun p => block k p.1 = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [permCoxeterSystem_length_eq_card_inversion]
  change invs.card = _
  rw [hcard]
  apply Finset.sum_congr rfl
  intro i _
  rw [permCoxeterSystem_length_eq_card_inversion]
  symm
  let e := blockPoint k i
  have hinv (a b : Fin (k i)) :
      a < b ∧ blockPerms k w i b < blockPerms k w i a ↔
        (e a).1 < (e b).1 ∧ σ (e b).1 < σ (e a).1 := by
    rw [← blockPoint_lt k i a b,
      ← blockPoint_lt k i (blockPerms k w i b) (blockPerms k w i a),
      blockPerms_apply, blockPerms_apply]
  refine Finset.card_bij (fun p _ => ((e p.1).1, (e p.2).1)) ?_ ?_ ?_
  · intro p hp
    have h := hinv p.1 p.2 |>.mp (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, (e p.1).2⟩
  · intro p _ q _ hpq
    exact Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst hpq)))
      (e.injective (Subtype.ext (congrArg Prod.snd hpq)))
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hmem, hx⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hlt, hrev⟩ := (Finset.mem_filter.mp hmem).2
    have hle := block_monotone k hrev.le
    have hw := mem_fiberSubgroup.mp w.2
    change block k ((w : Equiv.Perm _) y) ≤ block k ((w : Equiv.Perm _) x) at hle
    rw [hw y, hw x] at hle
    have hy : block k y = i := (le_antisymm (block_monotone k hlt.le) hle).symm.trans hx
    let a := e.symm ⟨x, hx⟩
    let b := e.symm ⟨y, hy⟩
    have ha : (e a).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hb : (e b).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    have hw' : (e a).1 < (e b).1 ∧ σ (e b).1 < σ (e a).1 := by
      rw [ha, hb]
      exact ⟨hlt, hrev⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinv a b).mpr hw'⟩,
      Prod.ext ha hb⟩

-- The product of the one-block Poincaré sums is the scalar in Eq. (3).
private theorem block_poincare {R : Type*} [CommSemiring R] {r : ℕ} (k : Fin r → ℕ)
    [Fintype (fiberSubgroup (block k))] (x : R) :
    (∑ w : fiberSubgroup (block k), x ^ (permCoxeterSystem (∑ i, k i)).length
      (w : Equiv.Perm _)) =
      ∏ i, ∏ j ∈ Finset.range (k i), ∑ a ∈ Finset.range (j + 1), x ^ a := by
  classical
  simp_rw [length_eq_sum_blocks k, ← Finset.prod_pow_eq_pow_sum]
  let f (w : ∀ i, Equiv.Perm (Fin (k i))) := ∏ i, x ^ (permCoxeterSystem (k i)).length (w i)
  change (∑ w, f ((blockPerms k).toEquiv w)) = _
  rw [(blockPerms k).toEquiv.sum_comp f]
  change (∑ w : ∀ i, Equiv.Perm (Fin (k i)), ∏ i, x ^ (permCoxeterSystem (k i)).length (w i)) = _
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [sum_pow_permCoxeterSystem_length]
  have hrange : Finset.Icc 1 (k i) = Finset.Ico 1 (k i + 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  rw [hrange, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]

end ParabolicSymmetrizerLocal
