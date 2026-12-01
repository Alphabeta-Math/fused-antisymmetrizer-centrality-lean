import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.RegularInductionDotEvaluation

set_option maxHeartbeats 2000000

theorem ClassicalCentralSubsetSum : (∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i)
    (_ : IsUnit (Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex)))),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let A := MonoidAlgebra Complex W
    let A_S : Finset (Fin m) → A := fun S =>
      Finset.sum
        (Finset.filter (fun w : W => Equiv.Perm.support w ⊆ S) Finset.univ)
        (fun w => MonoidAlgebra.single w ((Equiv.Perm.sign w : Int) : Complex))
    let C_r : A :=
      Finset.sum (Finset.powersetCard r (Finset.univ : Finset (Fin m))) A_S
    ∀ x : A, Commute C_r x) :=
(by
  classical
  intro N r _ k _ _ m W A A_S C_r x
  -- Alphabeta Math, §6, p. 7, first paragraph. Steps 1–3 below expand
  -- its conjugation argument. The registered RegularInductionDotEvaluation
  -- supplies the scoped-dot interpretation from §2. Here the equality is
  -- proved directly on the signed basis terms of the group algebra.
  -- The sums are unnormalized, so the proof works for the resulting r and m
  -- independently of the block positivity and factorial unit hypotheses.
  have transport (g : W) (c : Complex) (S : Finset (Fin m)) :
      MonoidAlgebra.single g c * A_S S =
        A_S (S.map g.toEmbedding) * MonoidAlgebra.single g c := by
    -- Step 1. Conjugation transports the support filter and preserves sign.
    -- Write the conjugation identity with the right factor moved across,
    -- which establishes the formula for every scalar on the basis monomial.
    simp only [A_S, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_equiv (MulAut.conj g).toEquiv ?_ ?_
    · intro w
      change
        w ∈ Finset.filter (fun u : W => u.support ⊆ S) Finset.univ ↔
          g * w * g⁻¹ ∈
            Finset.filter (fun u : W => u.support ⊆ S.map g.toEmbedding) Finset.univ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.Perm.support_conj (σ := g) (τ := w), Finset.map_subset_map]
    · intro w _
      have sign_eq : Equiv.Perm.sign (g * w * g⁻¹) = Equiv.Perm.sign w := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, map_inv,
          mul_comm (Equiv.Perm.sign g) (Equiv.Perm.sign w), mul_assoc,
          mul_inv_cancel, mul_one]
      change MonoidAlgebra.single g c *
          MonoidAlgebra.single w ((Equiv.Perm.sign w : Int) : Complex) =
        MonoidAlgebra.single (g * w * g⁻¹)
          ((Equiv.Perm.sign (g * w * g⁻¹) : Int) : Complex) *
          MonoidAlgebra.single g c
      rw [sign_eq]
      simp only [MonoidAlgebra.single_mul_single, mul_assoc,
        inv_mul_cancel, mul_one, mul_comm c]
  have commute_single (g : W) (c : Complex) :
      Commute C_r (MonoidAlgebra.single g c) := by
    -- Step 2. Relabel the subsets by g. Cardinality is preserved, so this
    -- gives a bijection on precisely the r-element subsets.
    apply Eq.symm
    simp only [C_r, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_equiv g.finsetCongr ?_ ?_
    · intro S
      simp only [Equiv.finsetCongr_apply, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.card_map]
    · intro S _
      exact transport g c S
  -- Step 3. An arbitrary group-algebra element is a finite sum of monomials.
  refine MonoidAlgebra.induction_linear (motive := fun y => Commute C_r y) x ?_ ?_ ?_
  · exact Commute.zero_right C_r
  · intro y z hy hz
    exact hy.add_right hz
  · exact commute_single)

#print axioms ClassicalCentralSubsetSum
