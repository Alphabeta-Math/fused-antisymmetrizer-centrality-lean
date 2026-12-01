by
  classical
  intro R _ q N r hr k hk m qInteger QP hQP H W cs blockCoordinates block part
    blocks parts P J I JIndices B Tw e a D DJ Z β Counts transversal selected
    doubleCoset F gen rels Tensor pure omega
  let _ : Finite Counts := Finite.of_injective
    (fun α : Counts => fun i : Fin r =>
      (⟨α.val i, Nat.lt_succ_of_le (α.property.1 i)⟩ : Fin (k i + 1)))
    (fun _ _ h => Subtype.ext (funext (fun i => congrArg Fin.val (congrFun h i))))
  let _ : Fintype Counts := Fintype.ofFinite Counts
  have hsame (x y : Fin m) : part x = part y ↔ (x.val < r ↔ y.val < r) := by
    by_cases hx : x.val < r <;> by_cases hy : y.val < r <;> simp [part, hx, hy]
  obtain ⟨_, hJ, d, hd, _⟩ := ParabolicLengthAdditiveDecomposition.{0} N hr k hk
  have hJindices : J = cs.parabolic JIndices := by
    change J = cs.parabolic {i | _}
    convert hJ using 2
    ext i
    exact (hsame (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)).symm
  have hsection (α : Counts) :
      (∀ j : Fin 2, StrictMonoOn (d α) (parts j : Set (Fin m))) ∧
      (∀ i : Fin r, blocks i ∩ (parts 0).map (d α).toEmbedding = selected α i ∧
        blocks i ∩ (parts 1).map (d α).toEmbedding = blocks i \ selected α i) :=
    ⟨(hd α).1, (hd α).2.1⟩
  -- The canonical count section from the length decomposition has exactly
  -- the first row of its matrix as its label. Use the registered matrix
  -- equivalence (Xiao §7.2, steps 1–2) for the label of an arbitrary lift.
  obtain ⟨classify, hentry, _⟩ := ParabolicDoubleCosetMatrices N hr k hk
  let label (w : W) : Counts := classify (doubleCoset w)
  have hlabel_d (α : Counts) : label (d α) = α := by
    apply Subtype.ext
    funext i
    have hcount := ((hd α).2.2.1 (d α)).mp rfl i
    have hcell : (label (d α)).val i =
        (blocks i ∩ (parts 0).map (d α).toEmbedding).card := by
      simpa only [ite_true] using hentry (d α) 0 i
    exact hcell.trans hcount
  have hlabel (w : W) (α : Counts) :
      doubleCoset w = doubleCoset (d α) ↔ label w = α := by
    calc
      doubleCoset w = doubleCoset (d α) ↔ label w = label (d α) :=
        classify.injective.eq_iff.symm
      _ ↔ _ := by rw [hlabel_d α]
  refine ⟨d, hsection, ?_⟩
  intro Γ X project partialNorm eCoupon
  -- Equation (7) supplies the typed cup, insertion, cap and outer actions.
  -- Keep their actual balanced quotient and the left regular extension.
  obtain ⟨left, right, hleft, hright, hcomm, _, cup, insert, cap, hcup, hinsert, hcap,
    hcupActions, hinsertActions, hcapActions, _⟩ := TypedHeckeCurlEvaluation R q N hr k hk hQP
  change ∀ h u v : H, left h (pure u v) = pure (h * u) v at hleft
  change ∀ u v : H, insert (pure u v) = pure (u * a) v at hinsert
  change ∀ u v : H, cap (pure u v) = u * v at hcap
  change ∀ h : H, cup h = left h omega at hcup
  have hstep (i : Fin (m - 1)) (hi : i ∈ JIndices) (w : W) :
      doubleCoset (w * cs.simple i) = doubleCoset w := by
    have hs : cs.simple i ∈ J := hJindices ▸ cs.simple_mem_parabolic hi
    exact DoubleCoset.mk_mul_mem ⟨_, hs⟩ w
  have hprojectBal (α : Counts) (u : H) (b : B) :
      project α (u * b.val) = project α u * b.val :=
    closedMackey_project_mul q JIndices doubleCoset (doubleCoset (d α)) hstep u b
  let leftB : Module B H := Module.compHom H (Subalgebra.val B).toRingHom
  let rightB : Module (MulOpposite B) H :=
    Module.compHom H (RingHom.op (Subalgebra.val B).toRingHom)
  -- The registered owner universal property applies to these restricted
  -- regular actions. The generator calculation above extends the reviewed
  -- q ≠ 1 summand stability to the all-q projector needed for descent.
  have hTensor := @BalancedTensorUniversalProperty.{_, _, _, _} B H H
    inferInstance inferInstance inferInstance rightB leftB
  have hpAdd (u u' v : H) : pure (u + u') v = pure u v + pure u' v :=
    hTensor.1.1 u u' v
  have hpZero (v : H) : pure 0 v = 0 := by
    have h := hpAdd 0 0 v
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero (pure 0 v)).trans h)).symm
  have hdescend (α : Counts) :
      ∃ f : AddMonoid.End Tensor, ∀ u v : H, f (pure u v) = pure (project α u) v := by
    refine ((hTensor.2 Tensor).1 ⟨fun p => pure (project α p.1) p.2, ?_, ?_, ?_⟩).exists
    · intro u u' v
      change pure (project α (u + u')) v = pure (project α u) v + pure (project α u') v
      rw [map_add, hpAdd]
    · intro u v v'
      exact hTensor.1.2.1 (project α u) v v'
    · intro b u v
      change pure (project α (u * b.val)) v = pure (project α u) (b.val * v)
      rw [hprojectBal]
      exact hTensor.1.2.2 b (project α u) v
  choose projectFirst hprojectFirst using hdescend
  have hprojectBasis (α : Counts) (w : W) :
      project α (Tw w) = if doubleCoset w = doubleCoset (d α) then Tw w else 0 := by
    simpa only [Tw, TauCeti.TypeAHeckeAlgebra.coe_basisTw] using
      (Module.Basis.constr_basis (TauCeti.TypeAHeckeAlgebra.basisTw q cs) R
        (fun w => if doubleCoset w = doubleCoset (d α) then Tw w else 0) w)

  let term (w : W) : H := e * Tw w * a * Tw w⁻¹ * e
  let component (α : Counts) := LinearMap.mulRight H (partialNorm α)
  -- The count labels partition DJ. Evaluate the sum of linear maps
  -- at an arbitrary input and reindex by the full finite label type.
  have htotal : LinearMap.mulRight H (e * Z * e) = ∑ α : Counts, component α := by
    have hcompressSum : e * Z * e = DJ.sum term := by
      change e * DJ.sum (fun w => Tw w * a * Tw w⁻¹) * e = DJ.sum term
      simp only [Finset.mul_sum, Finset.sum_mul, term, mul_assoc]
    have hfibers (α : Counts) :
        DJ.filter (fun w => doubleCoset w = doubleCoset (d α)) =
          DJ.filter (fun w => label w = α) :=
      Finset.filter_congr (fun w _ => hlabel w α)
    have hsum : (∑ α : Counts, partialNorm α) = DJ.sum term := by
      calc
        _ = ∑ α : Counts, (DJ.filter (fun w => label w = α)).sum term :=
          Finset.sum_congr rfl (fun α _ => congrArg (fun s : Finset W => s.sum term) (hfibers α))
        _ = _ := Finset.sum_fiberwise DJ label term
    apply LinearMap.ext
    intro h
    simp only [LinearMap.sum_apply, LinearMap.mulRight_apply, component]
    rw [hcompressSum, ← hsum, Finset.mul_sum]
  refine ⟨left, right, cup, projectFirst, insert, cap, component, hleft, hright, hcomm,
    hcup, hcupActions, hprojectFirst, hinsert, hcap, hinsertActions, hcapActions, ?_,
    fun _ => rfl, htotal, ?_⟩
  · intro α h
    have hcupOne : cup 1 = omega := by rw [hcup, map_one]; rfl
    -- Close the PBW projection of the finite cup at 1, with both e coupons
    -- on the regular boundary. The projection can be applied term by term
    -- before left multiplication by the input. The sandwich identity here
    -- is linear in the summands and uses only associativity with e.
    -- The symmetrizer identities enter through ExactParabolicCompression.
    change h * partialNorm α = cap (insert (left (h * e) (projectFirst α (cup 1)))) * e
    rw [hcupOne]
    change h * ((DJ.filter (fun w => doubleCoset w = doubleCoset (d α))).sum term) =
      cap (insert (left (h * e) (projectFirst α
        (DJ.sum (fun w => pure (Tw w) (Tw w⁻¹)))))) * e
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    rw [hprojectFirst, hprojectBasis]
    by_cases hw : doubleCoset w = doubleCoset (d α)
    · simp only [ite_eq_left hw, hleft, hinsert, hcap]
      simp only [term, mul_assoc]
    · simp only [ite_eq_right hw, hpZero]
      simp only [map_zero, mul_zero, zero_mul]
  · -- Crampé–Poulain d’Andecy, arXiv:2001.11372v1, proof of Proposition
    -- 9.5(1), calls an ideal generator a minimal central idempotent.
    -- At q = 1, 1 − s generates the sign ideal of ℂ[S₂] and squares to
    -- 2(1 − s). The compression here uses the manuscript’s actual scalar
    -- and inverse word unit, with no idempotency assumption on X.
    -- https://arxiv.org/abs/2001.11372v1
    -- Alphabeta Math's full quantum norm proof, steps 2–4. The registered
    -- compression computes the scalar after collision and inverse replacement.
    -- Identify its positive word unit using the common block-start shuffle.
    obtain ⟨g, hgfirst, hgafter, hglift, _⟩ :=
      FusedAntisymmetrizerIdentification R q N hr k hk hQP
    let first (i : Fin r) : Fin m := finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
    have hgFirst (x : Fin m) (hx : x.val < r) : g x = first ⟨x.val, hx⟩ := hgfirst x hx
    have hrm : r ≤ m := by
      calc
        r = ∑ _i : Fin r, 1 := by simp
        _ ≤ m := Finset.sum_le_sum (fun i _ => hk i)
    have hpart0 (x : Fin m) : x ∈ parts 0 ↔ x.val < r := by
      by_cases hx : x.val < r <;> simp [parts, part, hx]
    have hpart1 (x : Fin m) : x ∈ parts 1 ↔ r ≤ x.val := by
      by_cases hx : x.val < r <;> simp [parts, part, hx, Nat.le_of_not_lt]
    have hfirstCoord (i : Fin r) : blockCoordinates (first i) = ⟨i, ⟨0, hk i⟩⟩ :=
      Equiv.symm_apply_apply _ _
    have hgImage (y : Fin m) : (g.symm y).val < r ↔ (blockCoordinates y).2.val = 0 := by
      constructor
      · intro hy
        have h : y = first ⟨(g.symm y).val, hy⟩ :=
          (g.apply_symm_apply y).symm.trans (hgFirst _ hy)
        rw [h, hfirstCoord]
      · intro hy
        have hstart : first (block y) = y := by
          apply (finSigmaFinEquiv (n := k)).symm.injective
          change blockCoordinates (first (block y)) = blockCoordinates y
          rw [hfirstCoord]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hy.symm))
        let x : Fin m := ⟨(block y).val, lt_of_lt_of_le (block y).isLt hrm⟩
        have hx : x.val < r := (block y).isLt
        have hgx : g x = y := (hgFirst x hx).trans hstart
        rw [← hgx, g.symm_apply_apply]
        exact hx
    have hdImage (y : Fin m) :
        ((d transversal).symm y).val < r ↔ (blockCoordinates y).2.val = 0 := by
      rw [← hpart0, ← Finset.mem_map_equiv]
      have hcell := ((hsection transversal).2 (block y)).1
      have hy : y ∈ blocks (block y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hmem : y ∈ (parts 0).map (d transversal).toEmbedding ↔
          y ∈ selected transversal (block y) := by
        rw [← hcell, Finset.mem_inter]
        exact ⟨fun h => ⟨hy, h⟩, And.right⟩
      rw [hmem]
      change y ∈ (blocks (block y)).filter (fun x => (blockCoordinates x).2.val < 1) ↔ _
      rw [Finset.mem_filter, and_iff_right hy, Nat.lt_one_iff]
    have hgBefore : StrictMonoOn g {x : Fin m | x.val < r} := by
      intro x hx y hy hxy
      rw [hgFirst x hx, hgFirst y hy]
      exact TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff.mpr (Or.inl hxy)
    have hdBefore : StrictMonoOn (d transversal) {x : Fin m | x.val < r} :=
      fun x hx y hy hxy => (hsection transversal).1 0 ((hpart0 x).mpr hx) ((hpart0 y).mpr hy) hxy
    have hdAfter : StrictMonoOn (d transversal) {x : Fin m | r ≤ x.val} :=
      fun x hx y hy hxy => (hsection transversal).1 1 ((hpart1 x).mpr hx) ((hpart1 y).mpr hy) hxy
    have hgEq : g = d transversal := closedMackey_shuffle_eq hrm g (d transversal)
      hgBefore hdBefore hgafter hdAfter (fun y => (hgImage y).trans (hdImage y).symm)
    let word : List (Fin (m - 1)) :=
      List.flatMap (fun i : Fin r =>
        List.filter (fun j : Fin (m - 1) =>
          decide (i.val ≤ j.val ∧ j.val < Finset.sum (Finset.Iio i) k))
          (List.reverse (List.finRange (m - 1)))) (List.finRange r)
    let lift : Units H := (word.map (TauCeti.TypeAHeckeAlgebra.unitT q)).prod
    have hunit : Γ = lift := by
      apply Units.ext
      calc
        (Γ : H) = Tw (d transversal) := IsUnit.unit_spec _
        _ = Tw g := congrArg Tw hgEq.symm
        _ = (lift : H) := hglift
    have hcompress : e * Z * e = β • X := by
      change e * Z * e = β • (e * (Γ : H) * a * (↑(Γ⁻¹) : H) * e)
      rw [hunit]
      exact ExactParabolicCompression R q N hr k hk hQP
    rw [← htotal, hcompress]
    apply LinearMap.ext
    intro h
    simp only [LinearMap.mulRight_apply, LinearMap.smul_apply, mul_smul_comm]
