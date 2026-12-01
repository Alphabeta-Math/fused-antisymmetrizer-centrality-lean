private theorem centralRelativeNorm_pair {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (δ : R) (S Y : A) (hS : S * S = 1 + δ • S) :
    Commute (Y + S * Y * S) S := by
  -- Lemma 3.1 uses the quadratic in both products. Use the normalized
  -- relation from Alphabeta Math's rank-one example, step 1.1, inside the
  -- arbitrary-coefficient type-A algebra with an arbitrary ambient element Y.
  -- https://alphabetamath.cc/item/ex-hh-rank-one-hecke-multiplication-in-both-normalizations
  show (Y + S * Y * S) * S = S * (Y + S * Y * S)
  rw [add_mul, mul_add, mul_assoc (S * Y) S S, ← mul_assoc S (S * Y) S,
    ← mul_assoc S S Y, hS]
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  ac_rfl

private theorem centralRelativeNorm_ascent {R : Type*} [CommRing R] {q : Units R}
    {m : Nat} (i : Fin (m - 1)) (d : Equiv.Perm (Fin m))
    (h : (TauCeti.permCoxeterSystem m).length ((TauCeti.permCoxeterSystem m).simple i * d) =
      (TauCeti.permCoxeterSystem m).length d + 1) :
    let cs := TauCeti.permCoxeterSystem m
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let T := TauCeti.TypeAHeckeAlgebra.T q i
    T * Tw d = Tw (cs.simple i * d) ∧
      Tw d⁻¹ * T = Tw ((cs.simple i * d)⁻¹) := by
  intro cs Tw T
  -- Alphabeta Math's reduced-word independence proof, step 2.1, uses
  -- length-additive concatenation in each direction. The native theorem
  -- Tw_mul_Tw supplies that calculation. Inverting in the Coxeter group
  -- establishes the second ascent for the positive lift of the reversed word.
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  have hLeft : cs.length (cs.simple i * d) = cs.length (cs.simple i) + cs.length d := by
    rw [cs.length_simple, Nat.add_comm]
    exact h
  have hRight : cs.length (d⁻¹ * cs.simple i) = cs.length d⁻¹ + cs.length (cs.simple i) := by
    rw [← cs.inv_simple i, ← mul_inv_rev, cs.length_inv, cs.length_inv, cs.length_inv,
      cs.length_simple]
    exact h
  have hReverse : (cs.simple i * d)⁻¹ = d⁻¹ * cs.simple i := by
    rw [mul_inv_rev, cs.inv_simple]
  constructor
  · simpa only [TauCeti.TypeAHeckeAlgebra.Tw_simple] using
      (TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw (q := q) cs hLeft)
  · rw [hReverse]
    simpa only [TauCeti.TypeAHeckeAlgebra.Tw_simple] using
      (TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw (q := q) cs hRight)
