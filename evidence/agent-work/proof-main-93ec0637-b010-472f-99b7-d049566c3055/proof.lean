by
  intro R _ q N r _ k _ m qInteger QP _ H W cs length Tw first gamma _ _ Gamma
  classical
  -- The scheduled fused identification gives the manuscript's braid
  -- interpretation of Γ. Its defining value Tw gamma suffices for the
  -- calculation, so the proof works for any permutation and any unit q.
  obtain ⟨word, hred, hgamma⟩ := cs.exists_isReduced gamma
  let U := TauCeti.TypeAHeckeAlgebra.unitT (R := R) (n := m) q
  let T := TauCeti.TypeAHeckeAlgebra.T (R := R) (n := m) q
  let invT (i : Fin (m - 1)) : H := ↑(U i)⁻¹
  -- Reduced-word proof step 1.1 identifies the positive generator product
  -- once reducedness is established. Reverse the reduced word explicitly
  -- to obtain the positive lift of gamma⁻¹.
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  have hPositive : Tw (gamma⁻¹) = (word.reverse.map T).prod := by
    rw [hgamma, ← cs.wordProd_reverse]
    exact TauCeti.TypeAHeckeAlgebra.Tw_wordProd (q := q) cs hred.reverse
  have coe_prod (units : List Hˣ) :
      (↑units.prod : H) = (units.map (fun u : Hˣ => (u : H))).prod :=
    map_list_prod (Units.coeHom H) units
  have hUnit : Gamma = (word.map U).prod := by
    apply Units.ext
    change TauCeti.TypeAHeckeAlgebra.Tw q cs gamma = (↑((word.map U).prod) : H)
    rw [hgamma, TauCeti.TypeAHeckeAlgebra.Tw_wordProd (q := q) cs hred]
    rw [coe_prod]
    simp only [List.map_map, Function.comp_def, U, TauCeti.TypeAHeckeAlgebra.val_unitT]
  have hInverse : (↑(Gamma⁻¹) : H) = (word.reverse.map invT).prod := by
    rw [hUnit, List.prod_inv_reverse, coe_prod]
    simp only [List.map_reverse, List.map_map, Function.comp_def, invT]
  have hlength : length gamma = word.reverse.length := by
    rw [hgamma, List.length_reverse]
    exact hred.eq
  -- The empty word is covered by the zero difference in the induction base.
  -- Double-coset minimality and collision cancellation are used downstream.
  rw [hInverse, hPositive, hlength]
  exact (InverseLiftFiltration.inverse_word q m word.reverse).2
