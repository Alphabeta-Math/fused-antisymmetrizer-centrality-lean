import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.RightCosetShuffleDichotomy

open TauCeti

theorem two_block_poincare {R : Type*} [CommSemiring R] (x : R) (a b : Nat) :
    (∑ p : (Equiv.Perm.finSumPermHom a b).range,
      x ^ (permCoxeterSystem (a+b)).length p.val) =
    (∏ d ∈ Finset.Icc 1 a, ∑ j ∈ Finset.range d, x^j) *
    (∏ d ∈ Finset.Icc 1 b, ∑ j ∈ Finset.range d, x^j) := by
  classical
  calc
    _ = ∑ p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b),
        x ^ (permCoxeterSystem (a+b)).length (Equiv.Perm.finSumPerm p.1 p.2) := by
      calc
        _ = ∑ p, x ^ (permCoxeterSystem (a+b)).length
            (((Equiv.Perm.finSumPermEquivRange a b) p).val) :=
          ((Equiv.Perm.finSumPermEquivRange a b).toEquiv.sum_comp
            (fun p => x ^ (permCoxeterSystem (a+b)).length p.val)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Equiv.Perm.coe_finSumPermEquivRange]
    _ = (∑ s : Equiv.Perm (Fin a), x ^ (permCoxeterSystem a).length s) *
        (∑ t : Equiv.Perm (Fin b), x ^ (permCoxeterSystem b).length t) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Equiv.Perm.permCoxeterSystem_length_finSumPerm, pow_add, ← Finset.mul_sum]
      rw [Finset.sum_mul]
    _ = _ := by rw [sum_pow_permCoxeterSystem_length, sum_pow_permCoxeterSystem_length]

#print axioms two_block_poincare
