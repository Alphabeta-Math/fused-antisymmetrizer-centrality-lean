by
  classical
  intro R _ q N r _hr k _hk m blockCoordinates block P qInteger QP hQP H cs length T Tw e
  let : Fintype P := Fintype.ofFinite _
  let J : Set (Fin (m - 1)) := {i | block (TauCeti.BraidGroup.strand i) =
    block (TauCeti.BraidGroup.strandSucc i)}
  have hP : cs.parabolic J = P := ParabolicSymmetrizerLocal.block_parabolic k
  let : Fintype (cs.parabolic J) := Fintype.ofFinite _
  let reindex : cs.parabolic J ≃ P :=
    (Equiv.refl (Equiv.Perm (Fin m))).subtypeEquiv (fun p => by
      change p ∈ cs.parabolic J ↔ p ∈ P
      rw [hP])
  let C : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs J (q : R)
  have hC : C = ∑ p : P, (q : R) ^ length p.1 • Tw p.1 := by
    change TauCeti.TypeAHeckeAlgebra.parabolicEigenSum _ _ _ = _
    rw [TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_eq_sum]
    exact (reindex.sum_comp (fun p : P => (q : R) ^ length p.1 • Tw p.1))
  have he : e = (↑hQP.unit⁻¹ : R) • C :=
    congrArg ((↑hQP.unit⁻¹ : R) • ·) hC.symm

  -- Manuscript §1, Eqs. (1)–(3). Alphabeta Math's reduced-word independence
  -- and length multiplication proof, steps 2.1 and 3.1, supplies the model
  -- for the two multiplication cases (the reduced word and the quadratic).
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  -- The native eigen-sum supplier packages both cases coefficientwise.
  -- Its weight hypothesis is the scalar quadratic at q. These native type-A
  -- lemmas already supply the required multiplication and reduced-word
  -- arguments. The unequal-parameter parabolic embedding is unnecessary here,
  -- and hQP is the unit assumption used directly in the normalization.
  have hq : (q : R) * (q : R) = ((q : R) - ↑q⁻¹) * (q : R) + 1 := by simp [sub_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hiJ : i ∈ J := by
      change (TauCeti.permCoxeterSystem m).simple i ∈ TauCeti.fiberSubgroup block at hi
      rw [TauCeti.permCoxeterSystem_simple] at hi
      have h := (TauCeti.mem_fiberSubgroup.mp hi) (TauCeti.BraidGroup.strand i)
      rw [TauCeti.BraidGroup.transposition_apply_strand] at h
      exact h.symm
    have hl : T i * C = (q : R) • C :=
      TauCeti.TypeAHeckeAlgebra.T_mul_parabolicEigenSum cs J hq hiJ
    have hh : C * T i = (q : R) • C :=
      TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_mul_T cs J hq hiJ
    rw [he, mul_smul_comm, smul_mul_assoc, hl, hh, smul_comm (↑hQP.unit⁻¹ : R)]
    exact ⟨rfl, rfl⟩
  · intro p hp
    have hpJ : p ∈ cs.parabolic J := hP.symm ▸ hp
    -- The supplier extends the generator action along a reduced word in J,
    -- using the reduced-word product (Alphabeta Math step 2.1).
    have hl : Tw p * C = (q : R) ^ length p • C :=
      TauCeti.TypeAHeckeAlgebra.Tw_mul_parabolicEigenSum cs J hq hpJ
    have hh : C * Tw p = (q : R) ^ length p • C :=
      TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_mul_Tw cs J hq hpJ
    rw [he, mul_smul_comm, smul_mul_assoc, hl, hh, smul_comm (↑hQP.unit⁻¹ : R)]
    exact ⟨rfl, rfl⟩
  · -- Eq. (3) also needs the normalization value. Factor the length sum
    -- over the consecutive blocks and use each symmetric group's Poincaré
    -- product. The one-block normalization supplier alone has J = univ.
    -- CP (arXiv:2001.11372v1), proof of Proposition 9.5(1), calls a
    -- one-dimensional semisimple ideal generator a minimal central idempotent.
    -- At q = 1, (1 - s)^2 = 2(1 - s) in ℂ[S₂]. Here the explicit unit
    -- normalization proves idempotence of the element in Eq. (3).
    have hnorm : (∑ p : cs.parabolic J, (q : R) ^ (2 * length p.1)) = QP := by
      calc
        (∑ p : cs.parabolic J, (q : R) ^ (2 * length p.1)) =
            ∑ p : P, (q : R) ^ (2 * length p.1) :=
          reindex.sum_comp (fun p : P => (q : R) ^ (2 * length p.1))
        _ = QP := by
          simp only [pow_mul]
          exact ParabolicSymmetrizerLocal.block_poincare k ((q : R) ^ 2)
    have hunit : IsUnit (∑ p : cs.parabolic J, (q : R) ^ (2 * length p.1)) :=
      hnorm.symm ▸ hQP
    have hunits : hunit.unit = hQP.unit := Units.ext (by
      rw [IsUnit.unit_spec, IsUnit.unit_spec, hnorm])
    have hidem : IsIdempotentElem e := by
      rw [he, ← hunits]
      exact TauCeti.TypeAHeckeAlgebra.isIdempotentElem_smul_parabolicEigenSum cs J hq hunit
    exact ⟨hidem, rfl⟩
