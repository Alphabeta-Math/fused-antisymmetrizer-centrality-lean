by
  -- Use both verified parameter arms of Lemma 7.2. Regularity for the
  -- seminormal block is proved in each arm, including q² = 1.
  refine ⟨?_, ?_⟩
  · intro q hq N hN s
    have reg : SignSchurNormalizationProof.Regular q := by
      intro d hd
      rcases hq with h | h
      · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
      · intro hz
        have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
          (pow_ne_zero 2 q.ne_zero) (d : Int)
        rw [hz, mul_zero, zpow_natCast] at hmul
        exact h d hd (sub_eq_zero.mp hmul.symm)
    exact SignSchurNormalizationProof.endpoint q reg N hN s
      (RelativeNormCharacterFormula.1 q hq N hN s)
  · intro N hN s
    let q : (RatFunc Complex)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    have reg : SignSchurNormalizationProof.Regular q := by
      intro d hd hz
      have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
        have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
          (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
        change TauCeti.TypeAHeckeAlgebra.additiveContent
          ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
        rw [hz, mul_zero, zpow_natCast] at hmul
        exact sub_eq_zero.mp hmul.symm
      rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
        ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
      have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
        ((RatFunc.algebraMap_injective Complex) hpow)
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
      omega
    exact SignSchurNormalizationProof.endpoint q reg N hN s
      (RelativeNormCharacterFormula.2 N hN s)
