import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

#check CoxeterSystem.existsUnique_isMinimalCosetRep_mul
#print axioms CoxeterSystem.existsUnique_isMinimalCosetRep_mul
#check CoxeterSystem.length_mul_of_isMinimalCosetRep
#print axioms CoxeterSystem.length_mul_of_isMinimalCosetRep
#check CoxeterSystem.IsMinimalCosetRep.eq_of_inv_mul_mem
#print axioms CoxeterSystem.IsMinimalCosetRep.eq_of_inv_mul_mem

theorem ParabolicMinimalRepresentatives :
∀ {S W : Type*} [Finite S] [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W),
  let length := CoxeterSystem.length cs
  let V := Finsupp S Real
  let rho := CoxeterSystem.geometricRepresentation cs
  let e : S → V := fun s => Finsupp.single s 1
  let roots : Set V := {a | ∃ (w : W) (s : S), rho w (e s) = a}
  let positiveRoots : Set V := {a | a ∈ roots ∧ ∀ s : S, 0 ≤ a s}
  let parabolic := CoxeterSystem.parabolic cs
  let _parabolicSpace : Set S → Submodule Real V :=
    fun J => Submodule.span Real (e '' J)
  let parabolicRoots : Set S → Set V :=
    fun J => {a | ∃ (u : W) (i : S), u ∈ parabolic J ∧ i ∈ J ∧ rho u (e i) = a}
  let _positiveParabolicRoots : Set S → Set V :=
    fun J => parabolicRoots J ∩ positiveRoots
  ∀ (I : Set S) (x : W),
    let coset : Set W := {y | ∃ u : W, u ∈ parabolic I ∧ y = x * u}
    let isMinimum : W → Prop :=
      fun d => d ∈ coset ∧ ∀ y : W, y ∈ coset → length d ≤ length y
    ∃ d : W, isMinimum d ∧
      (∀ y : W, isMinimum y → y = d) ∧
      ∃ u : W, u ∈ parabolic I ∧ x = d * u ∧ length x = length d + length u := by
  intro S W _ _ M cs length V rho e roots positiveRoots parabolic parabolicSpace
    parabolicRoots positiveParabolicRoots I x coset isMinimum
  -- Alphabeta Math, “Parabolic root subsystems and unique coset minima”, step 1.1
  -- invokes [F2] for the minimum and length-additive factorization in xW_I.
  -- TauCeti's generic Coxeter-system factorization supplies d and u directly.
  -- Its minimum predicate compares lengths in dW_I, so first identify dW_I with xW_I.
  obtain ⟨⟨d, u⟩, ⟨hd, hu, hx⟩, _⟩ := cs.existsUnique_isMinimalCosetRep_mul I x
  have sameCoset (y : W) : y ∈ coset ↔ ∃ v : W, v ∈ parabolic I ∧ y = d * v := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨u * v, mul_mem hu hv, by rw [hx, mul_assoc]⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨u⁻¹ * v, mul_mem (inv_mem hu) hv, ?_⟩
      rw [hx, mul_assoc, mul_inv_cancel_left]
  refine ⟨d, ⟨(sameCoset d).2 ⟨1, one_mem _, (mul_one d).symm⟩, ?_⟩, ?_,
    ⟨u, hu, hx, ?_⟩⟩
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := (sameCoset y).1 hy
    exact hd v hv
  · intro y hy
    obtain ⟨w, hw, hyw⟩ := hy.1
    have hyMinimal : cs.IsMinimalCosetRep I y := by
      intro v hv
      exact hy.2 (y * v) ⟨w * v, mul_mem hw hv, by rw [hyw, mul_assoc]⟩
    obtain ⟨v, hv, hyd⟩ := (sameCoset y).1 hy.1
    have hrelative : d⁻¹ * y ∈ parabolic I := by
      rw [hyd, inv_mul_cancel_left]
      exact hv
    exact (hd.eq_of_inv_mul_mem cs hyMinimal hrelative).symm
  · -- Step 1.1's length identity uses the same subgroup membership witness hu.
    -- The root criteria and inverted coset in steps 1.2, 1.3 and 2.1 are outside this endpoint.
    rw [hx]
    exact cs.length_mul_of_isMinimalCosetRep hd hu

#print axioms ParabolicMinimalRepresentatives
