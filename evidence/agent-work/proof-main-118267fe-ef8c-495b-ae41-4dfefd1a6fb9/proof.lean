by
  classical
  intro R _ q N r hr k hk m qInteger QP hQP H W cs length Tw coordinates first P e I a
    gamma hFirst hAfter Gamma X
  let block (x : Fin m) := (coordinates x).1
  let part (x : Fin m) := if x.val < r then (0 : Fin 2) else 1
  let B (i : Fin r) := Finset.univ.filter (fun x => block x = i)
  let A (j : Fin 2) := Finset.univ.filter (fun x => part x = j)
  let J := TauCeti.fiberSubgroup part
  -- Alphabeta Math, "Full quantum relative-norm proof", step 2 and manuscript §4.
  -- The compiled minimum is an existential witness. Identify it with the
  -- input gamma using the two-block shuffle criterion and uniqueness.
  obtain ⟨_, d₀, hdFirst, hdMono, hSurvives, hMin⟩ := UniqueCollisionFreeDoubleCoset N hr k hk
  have hrm : r ≤ m := calc
    r = ∑ _i : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, k i := Finset.sum_le_sum (fun i _ => hk i)
    _ = m := rfl
  have memFirst {x : Fin m} (hx : x.val < r) : x ∈ A 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left hx⟩
  have memAfter {x : Fin m} (hx : r ≤ x.val) : x ∈ A 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right (Nat.not_lt.mpr hx)⟩
  have hGamma : gamma = d₀ :=
    inverseReplacementShuffleEq hrm gamma d₀
      (fun x hx => (hFirst x hx).trans (hdFirst x hx).symm)
      (fun _ hx _ hy hxy => hdMono 0 (memFirst hx) (memFirst hy) hxy)
      hAfter (fun _ hx _ hy hxy => hdMono 1 (memAfter hx) (memAfter hy) hxy)
  obtain ⟨classify, hEntry, hRep⟩ := ParabolicDoubleCosetMatrices N hr k hk
  have vanishes (v : W) (hv : length v < length gamma) : a * Tw v * e = 0 := by
    have hvInv : length v⁻¹ < length d₀ := by
      rw [← hGamma]
      change cs.length v⁻¹ < cs.length gamma
      rw [cs.length_inv]
      exact hv
    have hOutside : DoubleCoset.mk P J v⁻¹ ≠ DoubleCoset.mk P J d₀ :=
      fun h => (Nat.not_lt.mpr (hMin v⁻¹ h).1) hvInv
    let α := classify (DoubleCoset.mk P J v⁻¹)
    have hRow (i : Fin r) :
        α.val i = (B i ∩ (A 0).map (Equiv.toEmbedding (v⁻¹ : W))).card := by
      have h := hEntry v⁻¹ 0 i
      change (if (0 : Fin 2) = 0 then α.val i else k i - α.val i) =
        (B i ∩ (A 0).map (Equiv.toEmbedding (v⁻¹ : W))).card at h
      rwa [ite_eq_left rfl] at h
    have hCollision : ∃ i : Fin r, 2 ≤ α.val i := by
      by_contra! hSmall
      exact hOutside ((hSurvives v⁻¹).mpr (fun i =>
        (hRow i).symm.trans_le (Nat.lt_succ_iff.mp (hSmall i))))
    obtain ⟨d, hd, hMono, hCells, _⟩ := hRep α
    have hClass : DoubleCoset.mk P J d = DoubleCoset.mk P J v⁻¹ :=
      hd.trans (classify.symm_apply_apply _)
    -- The table is for P–J classes. Invert the exact factors to use the
    -- J–P cancellation; the subgroup factors reverse order.
    obtain ⟨p, hp, j, hj, hFactor⟩ := DoubleCoset.eq.mp hClass
    have hReverse : v = j⁻¹ * d⁻¹ * p⁻¹ := by
      simpa only [inv_inv, mul_inv_rev, mul_assoc] using congrArg Inv.inv hFactor
    exact (MackeyCollisionCancellation R q N hr k hk hQP α d hMono hCells hCollision).2 v
      ⟨j⁻¹, J.inv_mem hj, p⁻¹, P.inv_mem hp, hReverse⟩
  -- Step 3 and manuscript Lemma 4.2. The compiled triangularity proof gives
  -- the strict length span. Check the sandwich kernel on its generators.
  let sandwich : H →ₗ[R] H :=
    { toFun := fun z => a * z * e
      map_add' := by intro x y; simp only [mul_add, add_mul]
      map_smul' := by intro c z; simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  have hSpan : Submodule.span R (Tw '' {v : W | length v < length gamma}) ≤ sandwich.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact LinearMap.mem_ker.mpr (vanishes v hv)
  have hDiff := InverseLiftLengthTriangularity R q N hr k hk hQP gamma hFirst hAfter
  have hZero : sandwich ((↑(Gamma⁻¹) : H) - Tw (gamma⁻¹)) = 0 :=
    LinearMap.mem_ker.mp (hSpan hDiff)
  have hSandwich : a * (↑(Gamma⁻¹) : H) * e = a * Tw (gamma⁻¹) * e := by
    rw [map_sub] at hZero
    exact sub_eq_zero.mp hZero
  refine ⟨hSandwich, ?_⟩
  -- FusedAntisymmetrizerIdentification connects Gamma to the source braid.
  -- Here the reviewed endpoint already defines Gamma by its value Tw gamma,
  -- so a separate appeal to the braid identification is unnecessary.
  change e * Tw gamma * a * (↑(Gamma⁻¹) : H) * e = e * Tw gamma * a * Tw (gamma⁻¹) * e
  simpa only [mul_assoc] using congrArg (fun z : H => (e * Tw gamma) * z) hSandwich
