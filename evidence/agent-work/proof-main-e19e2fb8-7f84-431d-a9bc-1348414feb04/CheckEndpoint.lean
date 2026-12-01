import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification

set_option maxHeartbeats 2000000

theorem SplitSymmetricTraceWeights : (
∀ {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    {Λ : Type*} [Fintype Λ] {d : Λ → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    (split : A ≃ₐ[K] (∀ i, Matrix (d i) (d i) K))
    (τ : A →ₗ[K] K),
    (∀ a b : A, τ (a * b) = τ (b * a)) →
    (∀ a : A, (∀ b : A, τ (a * b) = 0) → a = 0) →
    ∃ s : Λ → Kˣ, ∀ a : A,
      τ a = Finset.sum Finset.univ
        (fun i => (↑(s i) : K)⁻¹ * Matrix.trace (split a i))
) :=
(by
  classical
  intro K _ A _ _ _ Λ _ d _ _ _ split τ hsym hnd
  let embed (i : Λ) : Matrix (d i) (d i) K →ₗ[K] A :=
    split.symm.toLinearMap.comp (LinearMap.single K (fun j => Matrix (d j) (d j) K) i)
  have split_embed (i : Λ) (M : Matrix (d i) (d i) K) :
      split (embed i M) = Pi.single i M := by
    change split (split.symm (Pi.single i M)) = _
    exact split.apply_symm_apply _
  have embed_mul (i : Λ) (M N : Matrix (d i) (d i) K) :
      embed i M * embed i N = embed i (M * N) := by
    apply split.injective
    rw [map_mul, split_embed, split_embed, split_embed]
    funext j
    by_cases h : j = i
    · subst j
      simp [Pi.mul_apply]
    · simp [Pi.mul_apply, Pi.single_eq_of_ne h]
  -- Alphabeta Math, §7.1 (unnumbered), and the quantum proof, Step 4.
  -- Choose one diagonal unit in each nonempty block to define its coefficient.
  let base (i : Λ) : d i := Classical.choice (inferInstance : Nonempty (d i))
  let coefficient (i : Λ) : K := τ (embed i (Matrix.single (base i) (base i) 1))
  have swap_units (i : Λ) (M N : Matrix (d i) (d i) K) :
      τ (embed i (M * N)) = τ (embed i (N * M)) := by
    rw [← embed_mul, ← embed_mul]
    exact hsym _ _
  have diag_unit (i : Λ) (p : d i) :
      τ (embed i (Matrix.single p p 1)) = coefficient i := by
    simpa only [Matrix.single_mul_single_same, mul_one, coefficient] using
      swap_units i (Matrix.single p (base i) 1) (Matrix.single (base i) p 1)
  have offdiag_unit (i : Λ) (p q : d i) (hpq : p ≠ q) :
      τ (embed i (Matrix.single p q 1)) = 0 := by
    simpa only [Matrix.single_mul_single_same, mul_one,
      Matrix.single_mul_single_of_ne (1 : K) p q p hpq.symm 1, map_zero] using
      swap_units i (Matrix.single p p 1) (Matrix.single p q 1)
  -- Basis extensionality implements the matrix-unit expansion in Step 4.
  -- The calculation uses symmetry and therefore works in every characteristic
  -- without any division by a block dimension.
  have block_trace (i : Λ) (M : Matrix (d i) (d i) K) :
      τ (embed i M) = coefficient i * Matrix.trace M := by
    have h : τ.comp (embed i) =
        coefficient i • (Matrix.traceLinearMap (d i) K K) := by
      apply (Matrix.stdBasis K (d i) (d i)).ext
      rintro ⟨p, q⟩
      rw [Matrix.stdBasis_eq_single]
      change τ (embed i (Matrix.single p q 1)) =
        coefficient i * Matrix.trace (Matrix.single p q 1)
      by_cases hpq : p = q
      · subst q
        rw [diag_unit, Matrix.trace_single_eq_same, mul_one]
      · rw [offdiag_unit i p q hpq, Matrix.trace_single_eq_of_ne p q (1 : K) hpq, mul_zero]
    exact congrArg (fun f : Matrix (d i) (d i) K →ₗ[K] K => f M) h
  have decompose (a : A) : (∑ i, embed i (split a i)) = a := by
    apply split.injective
    rw [map_sum]
    simp only [split_embed]
    exact Finset.univ_sum_single (split a)
  have trace_eq (a : A) : τ a = ∑ i, coefficient i * Matrix.trace (split a i) := by
    calc
      τ a = τ (∑ i, embed i (split a i)) := congrArg τ (decompose a).symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => block_trace i _
  -- Step 4 nondegeneracy test. A zero coefficient would put the chosen
  -- supported diagonal unit in the left radical of the pairing.
  have coefficient_ne_zero (i : Λ) : coefficient i ≠ 0 := by
    intro hi
    let E : Matrix (d i) (d i) K := Matrix.single (base i) (base i) 1
    have hz : embed i E = 0 := by
      apply hnd
      intro b
      rw [trace_eq]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : j = i
      · subst j
        rw [hi, zero_mul]
      · have hblock : split (embed i E * b) j = 0 := by
          rw [map_mul, Pi.mul_apply, split_embed, Pi.single_eq_of_ne h, zero_mul]
        simp [hblock]
    have hentry : E (base i) (base i) = 0 := by
      have he := congrArg (fun a : A => split a i (base i) (base i)) hz
      simpa only [split_embed, Pi.single_eq_same, map_zero, Pi.zero_apply,
        Matrix.zero_apply] using he
    exact one_ne_zero ((Matrix.single_apply_same (base i) (base i) (1 : K)).symm.trans hentry)
  refine ⟨fun i => Units.mk0 (coefficient i)⁻¹ (inv_ne_zero (coefficient_ne_zero i)), ?_⟩
  intro a
  simpa only [Units.val_mk0, inv_inv] using trace_eq a
)

#print axioms SplitSymmetricTraceWeights
