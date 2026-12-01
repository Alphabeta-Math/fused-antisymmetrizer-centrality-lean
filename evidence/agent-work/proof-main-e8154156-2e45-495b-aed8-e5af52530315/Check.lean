import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

set_option maxHeartbeats 2000000

theorem BlockParameterUnits : (
∀ (R : Type _) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
      (∀ (i : Fin r) (j : Nat), 1 ≤ j → j ≤ k i → IsUnit (qInteger j)) ∧
      (∀ i : Fin r, IsUnit (qInteger (k i))) ∧
      ((∃ i : Fin r, 2 ≤ k i) →
        IsUnit (1 + (q : R) ^ 2) ∧ IsUnit ((q : R) + (↑(q⁻¹) : R)))
) :=
(by
  intro R _ q N r _ k hk qInteger QP hQP
  -- Follow the unit argument in §1 (p. 2) in three steps.
  -- Step 1 extracts a factor of the block denominator.
  -- The route's verified list criterion applies after enumeration. Use
  -- Mathlib's finset criterion directly to keep both index sets symbolic.
  have factors : ∀ (i : Fin r) (j : Nat), 1 ≤ j → j ≤ k i → IsUnit (qInteger j) := by
    intro i j hj hji
    have hBlock : IsUnit (Finset.prod (Finset.range (k i))
        (fun n => qInteger (n + 1))) :=
      IsUnit.prod_univ_iff.mp hQP i
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    exact IsUnit.prod_iff.mp hBlock n (Finset.mem_range.mpr (Nat.lt_of_succ_le hji))
  -- Step 2 uses positivity to put each terminal index in range.
  refine ⟨factors, fun i => factors i (k i) (hk i) le_rfl, ?_⟩
  -- Step 3 expands the factor of index 2 and multiplies it by q⁻¹.
  rintro ⟨i, hi⟩
  have hTwo := factors i 2 (by decide) hi
  change IsUnit (Finset.sum (Finset.range 2) (fun n => ((q : R) ^ 2) ^ n)) at hTwo
  rw [Finset.sum_range_succ _ 1, Finset.sum_range_one, pow_zero, pow_one] at hTwo
  refine ⟨hTwo, ?_⟩
  have hMul : (↑(q⁻¹) : R) * (1 + (q : R) ^ 2) = (q : R) + (↑(q⁻¹) : R) := by
    rw [mul_add, mul_one, pow_two, ← mul_assoc, Units.inv_mul, one_mul, add_comm]
  exact hMul ▸ (q⁻¹).isUnit.mul hTwo)

#print axioms BlockParameterUnits
