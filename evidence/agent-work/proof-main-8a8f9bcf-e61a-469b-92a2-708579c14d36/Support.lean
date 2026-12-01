namespace HeckeCanonicalTraceDualityProof

open TauCeti TauCeti.TypeAHeckeAlgebra Equiv.Perm
open scoped TensorProduct

variable {R : Type} [CommRing R] {q : Rˣ}

-- Alphabeta Math, parabolic freeness step 2.1 sends each restricted
-- basis element to its ambient lift. Here the two maps use the same unit q
-- as the ambient algebra. Matching the generators sends each reduced
-- expression to its reindexed word, and length preservation proves reducedness.
-- https://alphabetamath.cc/item/thm-hh-parabolic-hecke-freeness-and-induced-bases
private theorem mapTw {a b : Nat}
    (f : TypeAHeckeAlgebra R q a →ₐ[R] TypeAHeckeAlgebra R q b)
    (g : Equiv.Perm (Fin a) →* Equiv.Perm (Fin b))
    (j : Fin (a - 1) → Fin (b - 1))
    (hs : ∀ i, g ((permCoxeterSystem a).simple i) = (permCoxeterSystem b).simple (j i))
    (hT : ∀ i, f (T q i) = T q (j i))
    (hlen : ∀ w, (permCoxeterSystem b).length (g w) = (permCoxeterSystem a).length w)
    (w : Equiv.Perm (Fin a)) :
    f (Tw q (permCoxeterSystem a) w) = Tw q (permCoxeterSystem b) (g w) := by
  have word (u : List (Fin (a - 1))) :
      g ((permCoxeterSystem a).wordProd u) = (permCoxeterSystem b).wordProd (u.map j) := by
    induction u with
    | nil => simp only [CoxeterSystem.wordProd_nil, List.map_nil, map_one]
    | cons i u ih =>
      simp only [CoxeterSystem.wordProd_cons, List.map_cons, map_mul, hs, ih]
  obtain ⟨u, hu, rfl⟩ := (permCoxeterSystem a).exists_isReduced w
  have hju : (permCoxeterSystem b).IsReduced (u.map j) := by
    rw [CoxeterSystem.IsReduced, ← word, hlen, hu.eq, List.length_map]
  rw [word, Tw_wordProd _ hu, Tw_wordProd _ hju, map_list_prod]
  simp only [List.map_map, Function.comp_def, hT]

private theorem blockProduct (r s : Nat)
    (v : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin s)) :
    castAdd R q r s (Tw q (permCoxeterSystem r) v) *
      natAdd R q r s (Tw q (permCoxeterSystem s) w) =
        Tw q (permCoxeterSystem (r + s)) (finSumPerm v w) := by
  let gL := (finSumPermHom r s).comp (MonoidHom.inl (Equiv.Perm (Fin r)) (Equiv.Perm (Fin s)))
  let gR := (finSumPermHom r s).comp (MonoidHom.inr (Equiv.Perm (Fin r)) (Equiv.Perm (Fin s)))
  have left : castAdd R q r s (Tw q (permCoxeterSystem r) v) =
      Tw q (permCoxeterSystem (r + s)) (finSumPerm v 1) := by
    change _ = Tw q (permCoxeterSystem (r + s)) (gL v)
    apply mapTw _ gL (fun i => ⟨i, by omega⟩)
    · intro i
      change finSumPerm ((permCoxeterSystem r).simple i) (1 : Equiv.Perm (Fin s)) = _
      simpa only [permCoxeterSystem_simple] using finSumPerm_transposition_one (l := s) i
    · exact castAdd_T
    · intro u
      change (permCoxeterSystem (r + s)).length (finSumPerm u (1 : Equiv.Perm (Fin s))) = _
      rw [permCoxeterSystem_length_finSumPerm, CoxeterSystem.length_one, add_zero]
  have right : natAdd R q r s (Tw q (permCoxeterSystem s) w) =
      Tw q (permCoxeterSystem (r + s)) (finSumPerm 1 w) := by
    change _ = Tw q (permCoxeterSystem (r + s)) (gR w)
    apply mapTw _ gR (fun i => ⟨r + i, by omega⟩)
    · intro i
      change finSumPerm (1 : Equiv.Perm (Fin r)) ((permCoxeterSystem s).simple i) = _
      simpa only [permCoxeterSystem_simple] using finSumPerm_one_transposition (k := r) i
    · exact natAdd_T
    · intro u
      change (permCoxeterSystem (r + s)).length (finSumPerm (1 : Equiv.Perm (Fin r)) u) = _
      rw [permCoxeterSystem_length_finSumPerm, CoxeterSystem.length_one, zero_add]
  have hmul : finSumPerm v (1 : Equiv.Perm (Fin s)) *
      finSumPerm (1 : Equiv.Perm (Fin r)) w = finSumPerm v w := by
    rw [finSumPerm_mul, mul_one, one_mul]
  -- Apply the length-additive product argument of parabolic freeness
  -- step 1.2 to the two adjacent blocks. The two-block length identity
  -- supplies the premise, including when either block has zero strands.
  let cs := permCoxeterSystem (r + s)
  have hadd : cs.length (finSumPerm v 1 * finSumPerm 1 w) =
      cs.length (finSumPerm v 1) + cs.length (finSumPerm 1 w) := by
    rw [hmul]
    simp only [cs, permCoxeterSystem_length_finSumPerm, CoxeterSystem.length_one,
      add_zero, zero_add]
  rw [left, right, Tw_mul_Tw cs hadd, hmul]

private theorem tracePBWBlockProduct (r s : Nat)
    (v : Equiv.Perm (Fin r)) (w : Equiv.Perm (Fin s)) :
    canonicalTrace (permCoxeterSystem (r + s))
      (castAdd R q r s (Tw q (permCoxeterSystem r) v) *
        natAdd R q r s (Tw q (permCoxeterSystem s) w)) =
      canonicalTrace (permCoxeterSystem r) (Tw q (permCoxeterSystem r) v) *
        canonicalTrace (permCoxeterSystem s) (Tw q (permCoxeterSystem s) w) := by
  classical
  have hone : finSumPerm v w = 1 ↔ v = 1 ∧ w = 1 := by
    constructor
    · intro h
      have hpair : (v, w) = (1, 1) := (finSumPermHom_injective r s) (by
        rw [finSumPermHom_apply, h, ← map_one (finSumPermHom r s)]
        rfl)
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    · rintro ⟨rfl, rfl⟩
      exact finSumPerm_one
  rw [blockProduct, canonicalTrace_Tw, canonicalTrace_Tw, canonicalTrace_Tw, hone]
  by_cases hv : v = 1 <;> by_cases hw : w = 1 <;> simp [hv, hw]

private theorem traceTensor (r s : Nat) :
    let ι : TensorProduct R (TypeAHeckeAlgebra R q r) (TypeAHeckeAlgebra R q s) →ₐ[R]
        TypeAHeckeAlgebra R q (r + s) :=
      Algebra.TensorProduct.lift (castAdd R q r s) (natAdd R q r s)
        (commute_castAdd_natAdd (R := R) (q := q))
    LinearMap.comp (canonicalTrace (permCoxeterSystem (r + s))) (AlgHom.toLinearMap ι) =
      LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid R R))
        (TensorProduct.map (canonicalTrace (q := q) (permCoxeterSystem r))
          (canonicalTrace (q := q) (permCoxeterSystem s))) := by
  -- Section 7.1's restriction identity follows on the tensor PBW basis.
  -- The scalar tensor unitor sends the two trace values to their product.
  intro ι
  apply ((basisTw q (permCoxeterSystem r)).tensorProduct (basisTw q (permCoxeterSystem s))).ext
  rintro ⟨v, w⟩
  simpa only [Module.Basis.tensorProduct_apply', coe_basisTw, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, ι, Algebra.TensorProduct.lift_tmul, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, smul_eq_mul] using
    (tracePBWBlockProduct (q := q) r s v w)

end HeckeCanonicalTraceDualityProof
