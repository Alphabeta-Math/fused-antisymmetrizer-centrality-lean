import Mathlib.RingTheory.Idempotents
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.RightCosetShuffleDichotomy
#check CoxeterSystem.exists_rightDescent_of_ne_one
#check CoxeterSystem.isRightDescent_iff
#check CoxeterSystem.existsUnique_mem_parabolic_mul
#check TauCeti.isRightDescent_permCoxeterSystem_iff
#check TauCeti.TypeAHeckeAlgebra.T_mul_parabolicEigenSum
#check TauCeti.TypeAHeckeAlgebra.isIdempotentElem_smul_parabolicEigenSum
#check TauCeti.fiberSubgroupMulEquivPiPerm
#check Equiv.Perm.permCoxeterSystem_length_finSumPerm
#check TauCeti.sum_pow_permCoxeterSystem_length
#print axioms TauCeti.sum_pow_permCoxeterSystem_length
#print axioms Equiv.Perm.permCoxeterSystem_length_finSumPerm
#print axioms TauCeti.TypeAHeckeAlgebra.isIdempotentElem_smul_parabolicEigenSum
#check Fintype.prod_sum
#check Finset.prod_range_succ

theorem icc_to_range {R : Type*} [CommMonoid R] (f : Nat → R) (n : Nat) :
    (∏ d ∈ Finset.Icc 1 n, f d) = ∏ j ∈ Finset.range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]
example {H : Type*} [Ring H] (e : H) (he : IsIdempotentElem e) :
    (Subtype.val (1 : IsIdempotentElem.Corner he) : H) = e := rfl
#print axioms icc_to_range
