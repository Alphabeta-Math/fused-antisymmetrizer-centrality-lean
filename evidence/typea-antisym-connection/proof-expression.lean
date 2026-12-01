by
  intro R instR q N r hr k hk m qInteger QP hQP H cs samePart I J HJ T signWeight a
  classical
  have hIJ : I ⊆ J := by
    intro i hi
    change i.val + 1 < r at hi
    change (i.val < r ↔ i.val + 1 < r)
    omega
  have hquad : signWeight * signWeight = ((q : R) - ↑q⁻¹) * signWeight + 1 := by
    simp [signWeight, sub_mul, mul_neg]
  have heig : ∀ i ∈ I, T i * a = signWeight • a ∧ a * T i = signWeight • a := by
    intro i hi
    exact ⟨TauCeti.TypeAHeckeAlgebra.T_mul_parabolicEigenSum cs I hquad hi,
      TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_mul_T cs I hquad hi⟩
  have haI : a ∈ TauCeti.TypeAHeckeAlgebra.parabolic q I :=
    TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_mem_parabolic cs I signWeight
  have haJ : a ∈ HJ := TauCeti.TypeAHeckeAlgebra.parabolic_mono hIJ haI
  refine ⟨heig, haJ, ?_⟩
  intro b
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := R) (s := T '' J)
  · exact b.property
  · rintro _ ⟨j, hj, rfl⟩
    by_cases hji : j ∈ I
    · rw [commute_iff_eq, (heig j hji).2, (heig j hji).1]
    · have hsep : ∀ i ∈ I, i.val + 2 ≤ j.val := by
        intro i hi
        change i.val + 1 < r at hi
        change (j.val < r ↔ j.val + 1 < r) at hj
        change ¬ (j.val + 1 < r) at hji
        omega
      have hja : Commute (T j) a := by
        apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := R) (s := T '' I)
        · exact haI
        · rintro _ ⟨i, hi, rfl⟩
          exact TauCeti.TypeAHeckeAlgebra.commute_T (Or.inr (hsep i hi))
      exact hja.symm
