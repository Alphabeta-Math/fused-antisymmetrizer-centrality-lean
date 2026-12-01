namespace ParabolicHeckeLocal

open CoxeterSystem Finsupp

private theorem mapAlternating {B U : Type*} (f : U → B) (i j : U) (n : Nat) :
    (alternatingWord i j n).map f = alternatingWord (f i) (f j) n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp [alternatingWord, ih]

private theorem respectsInclusion {B U R : Type*} [CommRing R]
    {M : CoxeterMatrix B} {N : CoxeterMatrix U} (f : U → B)
    (hM : ∀ i j, N.M i j = M.M (f i) (f j)) (v vi : B → R)
    (x y : FreeAlgebra R U) (h : rel N (v ∘ f) (vi ∘ f) x y) :
    FreeAlgebra.lift R (gen M v vi ∘ f) x = FreeAlgebra.lift R (gen M v vi ∘ f) y := by
  apply quotientMap_rel (M := N) (v ∘ f) (vi ∘ f) (gen M v vi ∘ f) (fun i => genQuad v vi (f i)) _ h
  intro i j _ _
  have hword (i j : U) : (braidWord N i j).map f = braidWord M (f i) (f j) := by
    change (alternatingWord i j (N.M i j)).map f = alternatingWord (f i) (f j) (M.M (f i) (f j))
    rw [hM]
    exact mapAlternating f i j _
  simpa only [← List.map_map, hword] using genBraid (M := M) v vi (f i) (f j)

private theorem coords {D U W R K A : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup A] [Module R A]
    (b : Module.Basis W R A) (k : Module.Basis U R K) (e : D × U ≃ W)
    (f : D → K →ₗ[R] A) (hf : ∀ d u, f d (k u) = b (e (d, u))) (x : A) :
    ∃! cs : D →₀ K, cs.sum (fun d a => f d a) = x := by
  let basisProd := b.reindex e.symm
  let equivalence : A ≃ₗ[R] D →₀ K :=
    basisProd.repr.trans ((Finsupp.curryLinearEquiv R).trans
      (Finsupp.mapRange.linearEquiv k.repr.symm))
  let sum : (D →₀ K) →ₗ[R] A := Finsupp.lsum R f
  have hsum : sum ∘ₗ equivalence.toLinearMap = LinearMap.id := by
    apply basisProd.ext
    rintro ⟨d, u⟩
    have he : equivalence (basisProd (d, u)) = Finsupp.single d (k u) := by
      change Finsupp.mapRange k.repr.symm (map_zero k.repr.symm)
        (basisProd.repr (basisProd (d, u))).curry = _
      rw [Module.Basis.repr_self, Finsupp.curry_single, Finsupp.mapRange_single,
        Module.Basis.repr_symm_single_one]
    change sum (equivalence (basisProd (d, u))) = basisProd (d, u)
    rw [he]
    simpa only [sum, Finsupp.lsum_single, basisProd, Module.Basis.reindex_apply, Equiv.symm_symm]
      using hf d u
  have hval (a : D →₀ K) : a.sum (fun d z => f d z) = equivalence.symm a := by
    have h := LinearMap.congr_fun hsum (equivalence.symm a)
    simpa [sum, Finsupp.lsum_apply] using h
  refine ⟨equivalence x, by exact (hval _).trans (equivalence.symm_apply_apply x), ?_⟩
  intro a ha
  exact equivalence.symm.injective ((hval a).symm.trans
    (ha.trans (equivalence.symm_apply_apply x).symm))

variable {B W R : Type*} [Group W] [CommRing R] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (J : Set B)

private abbrev DR := {d : W // ∀ j : J, cs.length d < cs.length (cs.simple j.val * d)}
private abbrev DL := {d : W // ∀ j : J, cs.length d < cs.length (d * cs.simple j.val)}

-- Alphabeta Math thm-hh-parabolic-hecke-freeness-and-induced-bases, steps 1.2 and 1.3. The multiplication equivalences
-- give the two orientations. Currying performs the two successive basis expansions.
private theorem cosetCoords (v vi : B → R) (K : Subalgebra R (H M v vi))
    (b : Module.Basis W R (H M v vi)) (hb : ∀ w, b w = tw cs v vi w)
    (bk : Module.Basis (cs.parabolic J) R K)
    (hk : ∀ u, (bk u).val = tw cs v vi u.val) :
    (∀ x : H M v vi, ∃! a : DR cs J →₀ K, a.sum (fun d z => z.val * tw cs v vi d.val) = x) ∧
    (∀ x : H M v vi, ∃! a : DL cs J →₀ K, a.sum (fun d z => tw cs v vi d.val * z.val) = x) := by
  let eR : DR cs J ≃ {d : W // ∀ i ∈ J, ¬cs.IsLeftDescent d i} :=
    Equiv.subtypeEquivRight (fun d => by
      constructor
      · intro h i hi hd
        exact (Nat.not_lt_of_ge (Nat.le_of_lt (h ⟨i, hi⟩))) hd
      · intro h j
        exact (cs.not_isLeftDescent_iff.mp (h j.val j.property)).symm ▸ Nat.lt_succ_self _)
  let eL : DL cs J ≃ {d : W // cs.IsMinimalCosetRep J d} :=
    Equiv.subtypeEquivRight (fun d => Iff.trans (by
      constructor
      · intro h i hi hd
        exact (Nat.not_lt_of_ge (Nat.le_of_lt (h ⟨i, hi⟩))) hd
      · intro h j
        exact (cs.not_isRightDescent_iff.mp (h j.val j.property)).symm ▸ Nat.lt_succ_self _)
      cs.isMinimalCosetRep_iff.symm)
  constructor
  · intro x
    let e := (Equiv.prodCongr eR (Equiv.refl (cs.parabolic J))).trans
      ((Equiv.prodComm _ _).trans (cs.parabolicProdEquiv J))
    let f (d : DR cs J) := (LinearMap.mulRight R (tw cs v vi d.val)).comp (Subalgebra.val K).toLinearMap
    refine coords (K := ↥K) b bk e f (fun d u => ?_) x
    change (bk u).val * tw cs v vi d.val = b (e (d, u))
    rw [hk, hb]
    exact twMul cs v vi (cs.length_mul_of_forall_not_isLeftDescent u.property (eR d).property)
  · intro x
    let e := (Equiv.prodCongr eL (Equiv.refl (cs.parabolic J))).trans
      (cs.minimalCosetRepProdParabolicEquiv J)
    let f (d : DL cs J) := (LinearMap.mulLeft R (tw cs v vi d.val)).comp (Subalgebra.val K).toLinearMap
    refine coords (K := ↥K) b bk e f (fun d u => ?_) x
    change tw cs v vi d.val * (bk u).val = b (e (d, u))
    rw [hk, hb]
    exact twMul cs v vi (cs.length_mul_of_isMinimalCosetRep (eL d).property u.property)

-- Steps 1.1 and 2.1 of the portal freeness proof. Build the restricted basis over
-- the ambient ring directly. Its lift injects by matching independent ambient vectors.
private theorem structureCore {N : CoxeterMatrix J} {U : Type*} [Group U]
    (csJ : CoxeterSystem N U) (entry : ∀ i j : J, N.M i j = M.M i.val j.val)
    {C : Type*} (color : B → C)
    (oddColor : ∀ i j, i ≠ j → Odd (M.M i j) → color i = color j)
    (v vi : B → R) (unitPair : ∀ i, v i * vi i = 1)
    (same : ∀ i j, color i = color j → v i - vi i = v j - vi j)
    (embedding : H N (v ∘ Subtype.val) (vi ∘ Subtype.val) →ₐ[R] H M v vi)
    (mapGen : ∀ j : J,
      embedding (gen N (v ∘ Subtype.val) (vi ∘ Subtype.val) j) = gen M v vi j) :
    let K := embedding.range
    (∀ j : J, embedding (gen N (v ∘ Subtype.val) (vi ∘ Subtype.val) j) = gen M v vi j) ∧
    Function.Injective embedding ∧ embedding.range = K ∧
    K = Algebra.adjoin R (Set.range (fun j : J => gen M v vi j.val)) ∧
    K.toSubmodule = Submodule.span R (Set.range (fun u : cs.parabolic J => tw cs v vi u.val)) ∧
    (∃ b : Module.Basis W R (H M v vi), ∀ w : W, b w = tw cs v vi w) ∧
    (∀ word : List B, cs.IsReduced word → tw cs v vi (cs.wordProd word) =
      (word.map (gen M v vi)).prod) ∧
    (∃ b : Module.Basis (cs.parabolic J) R K, ∀ u, (b u).val = tw cs v vi u.val) ∧
    (∀ x : H M v vi, ∃! a : DR cs J →₀ K, a.sum (fun d z => z.val * tw cs v vi d.val) = x) ∧
    (∀ x : H M v vi, ∃! a : DL cs J →₀ K, a.sum (fun d z => tw cs v vi d.val * z.val) = x) := by
  classical
  dsimp only
  let K := embedding.range
  let phi := csJ.parabolicHom cs entry
  have phiInj : Function.Injective phi := csJ.parabolicHom_injective entry
  have phiRange : phi.range = cs.parabolic J := by
    rw [csJ.range_parabolicHom entry]
    congr 1
    exact Subtype.range_coe
  let vJ : J → R := v ∘ Subtype.val
  let viJ : J → R := vi ∘ Subtype.val
  let bj := quotientBasis csJ vJ viJ (fun j => unitPair j.val) fun i j w h => by
    apply same
    apply equalColor csJ (color ∘ Subtype.val) _ h
    intro a b hab ho
    exact oddColor a.val b.val (fun h' => hab (Subtype.ext h')) (entry a b ▸ ho)
  let b := quotientBasis cs v vi unitPair
    (fun i j w h => same i j (equalColor cs color oddColor h))
  have lifted (w : U) : embedding (tw csJ vJ viJ w) = tw cs v vi (phi w) := by
    obtain ⟨word, hword, rfl⟩ := csJ.exists_isReduced w
    have hGen : ⇑embedding ∘ gen N vJ viJ = gen M v vi ∘ Subtype.val := funext mapGen
    change embedding (tw csJ vJ viJ (csJ.wordProd word)) =
      tw cs v vi (csJ.parabolicHom cs entry (csJ.wordProd word))
    rw [twWord csJ vJ viJ hword, csJ.parabolicHom_wordProd entry,
      twWord cs v vi ((csJ.isReduced_map_iff entry).mpr hword),
      map_list_prod, List.map_map, List.map_map, hGen]
  have images : ⇑embedding.toLinearMap ∘ ⇑bj.val = ⇑b.val ∘ ⇑phi := by
    funext w
    change embedding (bj.val w) = b.val (phi w)
    rw [bj.property, b.property, lifted]
  have hi : Function.Injective embedding := by
    apply LinearMap.injective_of_linearIndependent (f := embedding.toLinearMap) bj.val.span_eq
    rw [images]
    exact b.val.linearIndependent.comp phi phiInj
  have adjoined : K = Algebra.adjoin R (Set.range (fun j : J => gen M v vi j.val)) := by
    change embedding.range = _
    have hGen : ⇑embedding ∘ gen N vJ viJ = gen M v vi ∘ Subtype.val := funext mapGen
    rw [← Algebra.map_top, ← genAdjoin (M := N) vJ viJ, AlgHom.map_adjoin,
      ← Set.range_comp, hGen]
    rfl
  let e : U ≃ cs.parabolic J := (Equiv.ofInjective phi phiInj).trans
    (Equiv.subtypeEquivRight (fun w => show w ∈ phi.range ↔ w ∈ cs.parabolic J by rw [phiRange]))
  have he (w : U) : (e w).val = phi w := rfl
  let embedEquiv : H N vJ viJ ≃ₗ[R] K := LinearEquiv.ofInjective embedding.toLinearMap hi
  let bk := (bj.val.map embedEquiv).reindex e
  have hbk (u : cs.parabolic J) : (bk u).val = tw cs v vi u.val := by
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    change embedding (bj.val (e.symm u)) = _
    rw [bj.property, lifted, ← he, e.apply_symm_apply]
  have spanK : K.toSubmodule =
      Submodule.span R (Set.range (fun u : cs.parabolic J => tw cs v vi u.val)) := by
    have h : ⇑(Subalgebra.val K).toLinearMap ∘ ⇑bk = fun u => tw cs v vi u.val := funext hbk
    rw [← h, Set.range_comp, ← Submodule.map_span, bk.span_eq]
    ext x
    change x ∈ K ↔ ∃ y ∈ (⊤ : Submodule R K), (y : H M v vi) = x
    simp
  exact ⟨mapGen, hi, rfl, adjoined, spanK, ⟨b.val, b.property⟩,
    fun _ h => twWord cs v vi h, ⟨bk, hbk⟩, cosetCoords cs J v vi K b.val b.property bk hbk⟩

end ParabolicHeckeLocal
