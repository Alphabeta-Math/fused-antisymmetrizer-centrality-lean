namespace ParabolicHeckeLocal

open CoxeterSystem Finsupp

variable {B W R : Type*} [Group W] [CommRing R] {M : CoxeterMatrix B}

private def rel (M : CoxeterMatrix B) (v vi : B → R) (x y : FreeAlgebra R B) : Prop :=
  (∃ i : B,
    x = (FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R B) (v i)) *
      (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R B) (vi i)) ∧ y = 0) ∨
  (∃ i j : B, i ≠ j ∧ M.M i j ≠ 0 ∧
    x = ((braidWord M i j).map (FreeAlgebra.ι R)).prod ∧
    y = ((braidWord M j i).map (FreeAlgebra.ι R)).prod)

private abbrev H (M : CoxeterMatrix B) (v vi : B → R) := RingQuot (rel M v vi)

private def gen (M : CoxeterMatrix B) (v vi : B → R) (i : B) : H M v vi :=
  RingQuot.mkAlgHom R (rel M v vi) (FreeAlgebra.ι R i)

private noncomputable def tw (cs : CoxeterSystem M W) (v vi : B → R) (w : W) : H M v vi :=
  ((Classical.choose (cs.exists_isReduced w)).map (gen M v vi)).prod

private theorem quotientMap_rel {A : Type*} [Ring A] [Algebra R A] (v vi : B → R)
    (f : B → A)
    (quad : ∀ i, (f i - algebraMap R A (v i)) * (f i + algebraMap R A (vi i)) = 0)
    (braid : ∀ i j, i ≠ j → M.M i j ≠ 0 →
      ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod)
    {x y : FreeAlgebra R B} (h : rel M v vi x y) :
    FreeAlgebra.lift R f x = FreeAlgebra.lift R f y := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, hm, rfl, rfl⟩
  · simpa only [map_mul, map_sub, map_add, AlgHom.commutes, FreeAlgebra.lift_ι_apply, map_zero]
      using quad i
  · have hf : ⇑(FreeAlgebra.lift R f) ∘ FreeAlgebra.ι R = f :=
      funext (FreeAlgebra.lift_ι_apply f)
    simpa only [map_list_prod, List.map_map, hf] using braid i j hij hm

private theorem genQuad (v vi : B → R) (i : B) :
    (gen M v vi i - algebraMap R (H M v vi) (v i)) *
      (gen M v vi i + algebraMap R (H M v vi) (vi i)) = 0 := by
  have h : rel M v vi
      ((FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R B) (v i)) *
        (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R B) (vi i))) 0 :=
    Or.inl ⟨i, rfl, rfl⟩
  simpa only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero, gen]
    using RingQuot.mkAlgHom_rel R h

private theorem genBraid (v vi : B → R) (i j : B) :
    ((braidWord M i j).map (gen M v vi)).prod = ((braidWord M j i).map (gen M v vi)).prod := by
  by_cases hij : i = j
  · subst j
    rfl
  by_cases hm : M.M i j = 0
  · have hm' : M.M j i = 0 := (M.symmetric j i).trans hm
    simp [CoxeterSystem.braidWord, CoxeterSystem.alternatingWord, hm, hm']
  · have h : rel M v vi ((braidWord M i j).map (FreeAlgebra.ι R)).prod
        ((braidWord M j i).map (FreeAlgebra.ι R)).prod :=
      Or.inr ⟨i, j, hij, hm, rfl, rfl⟩
    have hgen : ⇑(RingQuot.mkAlgHom R (rel M v vi)) ∘ FreeAlgebra.ι R = gen M v vi := rfl
    simpa only [map_list_prod, List.map_map, hgen] using RingQuot.mkAlgHom_rel R h

private theorem genAdjoin (v vi : B → R) :
    Algebra.adjoin R (Set.range (gen M v vi)) = ⊤ := by
  have h : ⇑(RingQuot.mkAlgHom R (rel M v vi)) ∘ FreeAlgebra.ι R = gen M v vi := rfl
  rw [← h, Set.range_comp, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact eq_top_iff.mpr fun x _ => RingQuot.mkAlgHom_surjective R _ x

private theorem expandQuad {A : Type*} [Ring A] [Algebra R A]
    (x : A) (a b : R) (hab : a * b = 1) :
    (x - algebraMap R A a) * (x + algebraMap R A b) =
      x * x - ((a - b) • x + 1) := by
  rw [sub_mul, mul_add, mul_add, ← map_mul, hab, map_one, (Algebra.commutes b x).symm,
    ← Algebra.smul_def, ← Algebra.smul_def, sub_smul]
  abel

variable (cs : CoxeterSystem M W) (v vi : B → R)

-- Alphabeta Math lem-hh-reduced-word-independence-and-length-multiplication, step 1.1.
-- Matsumoto applies to the actual
-- quotient since the omitted diagonal and infinite-entry braid pairs are tautologies.
private theorem twWord {word : List B} (hword : cs.IsReduced word) :
    tw cs v vi (cs.wordProd word) = (word.map (gen M v vi)).prod := by
  obtain ⟨f, hf, -⟩ := TauCeti.existsUnique_reducedWordLift cs (gen M v vi) (genBraid v vi)
  let chosen := Classical.choose (cs.exists_isReduced (cs.wordProd word))
  have hchosen := Classical.choose_spec (cs.exists_isReduced (cs.wordProd word))
  change cs.IsReduced chosen ∧ cs.wordProd word = cs.wordProd chosen at hchosen
  change (chosen.map (gen M v vi)).prod = _
  rw [← hf chosen hchosen.1, ← hchosen.2, hf word hword]

private theorem twMul {x y : W} (h : cs.length (x * y) = cs.length x + cs.length y) :
    tw cs v vi x * tw cs v vi y = tw cs v vi (x * y) := by
  obtain ⟨word, hword, rfl⟩ := cs.exists_isReduced x
  obtain ⟨tail, htail, rfl⟩ := cs.exists_isReduced y
  have hcat : cs.IsReduced (word ++ tail) := by
    rw [CoxeterSystem.IsReduced, wordProd_append, h, hword.eq, htail.eq, List.length_append]
  rw [← wordProd_append, twWord cs v vi hword, twWord cs v vi htail,
    twWord cs v vi hcat, List.map_append, List.prod_append]

-- Reduced-word multiplication and spanning, steps 2.1, 3.1 and 4.1 of the same proof.
-- Left stability
-- suffices to span, so only the two left multiplication cases are needed here.
private theorem twSpan (unitPair : ∀ i, v i * vi i = 1) :
    Submodule.span R (Set.range (tw cs v vi)) = ⊤ := by
  let K := Submodule.span R (Set.range (tw cs v vi))
  have memTw (w : W) : tw cs v vi w ∈ K := Submodule.subset_span ⟨w, rfl⟩
  have tone : tw cs v vi (1 : W) = 1 := by
    simpa using twWord cs v vi (word := []) (by simp [CoxeterSystem.IsReduced])
  have ascent (i : B) (w : W) (h : ¬cs.IsLeftDescent w i) :
      gen M v vi i * tw cs v vi w = tw cs v vi (cs.simple i * w) := by
    have ts : tw cs v vi (cs.simple i) = gen M v vi i := by
      simpa using twWord cs v vi (word := [i]) (by simp [CoxeterSystem.IsReduced])
    rw [← ts, twMul cs v vi]
    rw [cs.not_isLeftDescent_iff.mp h, length_simple, add_comm]
  have stable (i : B) {x : H M v vi} (hx : x ∈ K) : gen M v vi i * x ∈ K := by
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨w, rfl⟩ := hy
      by_cases h : cs.IsLeftDescent w i
      · have hw : tw cs v vi w = gen M v vi i * tw cs v vi (cs.simple i * w) := by
          rw [ascent i _ (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp h),
            cs.simple_mul_simple_cancel_left]
        have hq := genQuad (M := M) v vi i
        rw [expandQuad _ _ _ (unitPair i), sub_eq_zero] at hq
        have hm : gen M v vi i * tw cs v vi w =
            (v i - vi i) • tw cs v vi w + tw cs v vi (cs.simple i * w) := by
          conv_lhs => rw [hw, ← mul_assoc, hq]
          rw [add_mul, smul_mul_assoc, ← hw, one_mul]
        rw [hm]
        exact K.add_mem (K.smul_mem _ (memTw w)) (memTw _)
      · rw [ascent i w h]
        exact memTw _
    | zero => simp
    | add _ _ _ _ hy hz => simpa only [mul_add] using K.add_mem hy hz
    | smul r _ _ hy => simpa only [mul_smul_comm] using K.smul_mem r hy
  refine eq_top_iff.mpr fun x htop => ?_
  clear htop
  have hx : x ∈ Algebra.adjoin R (Set.range (gen M v vi)) := by simp [genAdjoin]
  have h1 : (1 : H M v vi) ∈ K := tone ▸ memTw 1
  have every : ∀ y ∈ K, x * y ∈ K := by
    induction hx using Algebra.adjoin_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fun _ hy => stable i hy
    | algebraMap r =>
      exact fun y hy => by simpa only [← Algebra.smul_def] using K.smul_mem r hy
    | add a b _ _ ha hb =>
      exact fun y hy => by simpa only [add_mul] using K.add_mem (ha y hy) (hb y hy)
    | mul a b _ _ ha hb =>
      exact fun y hy => by simpa only [mul_assoc] using ha _ (hb y hy)
  simpa only [mul_one] using every 1 h1

-- Alphabeta Math thm-hh-generic-coxeter-hecke-standard-basis, steps 1.1, 2.1 and 3.1.
-- Descend the unequal-parameter left
-- operators through the split quadratic quotient and evaluate at the identity vector.
-- The reviewed Tw chooses a reduced word classically; twWord shows its value agrees
-- with every reduced expression, as required by the portal proof.
private noncomputable def quotientBasis (unitPair : ∀ i, v i * vi i = 1)
    (compatible : ∀ i j w, cs.simple i * w = w * cs.simple j → v i - vi i = v j - vi j) :
    {b : Module.Basis W R (H M v vi) // ∀ w, b w = tw cs v vi w} := by
  let c : B → R := fun i => v i - vi i
  let op : B → Module.End R (W →₀ R) := fun i => cs.heckeLeftMul (c i) i
  have quad (i : B) :
      (op i - algebraMap R _ (v i)) * (op i + algebraMap R _ (vi i)) = 0 := by
    rw [expandQuad (op i) _ _ (unitPair i), sub_eq_zero]
    exact cs.heckeLeftMul_mul_self (c i) i
  let rep : H M v vi →ₐ[R] Module.End R (W →₀ R) :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R op, fun {x y} h =>
      quotientMap_rel (M := M) v vi op quad (fun i j _ _ => braidOperators cs c compatible i j) h⟩
  have repGen : ⇑rep ∘ gen M v vi = op := by
    funext i
    change rep (gen M v vi i) = op i
    rw [gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  let ev : H M v vi →ₗ[R] W →₀ R := LinearMap.applyₗ (single 1 1) ∘ₗ rep.toLinearMap
  have evTw : ⇑ev ∘ tw cs v vi = ⇑(Finsupp.basisSingleOne : Module.Basis W R (W →₀ R)) := by
    funext w
    obtain ⟨word, hword, rfl⟩ := cs.exists_isReduced w
    change rep (tw cs v vi (cs.wordProd word)) (single 1 1) = single (cs.wordProd word) 1
    rw [twWord cs v vi hword, map_list_prod, List.map_map, repGen]
    exact reducedOperators cs c hword
  have hi : LinearIndependent R (tw cs v vi) := by
    apply LinearIndependent.of_comp ev
    rw [evTw]
    exact Finsupp.basisSingleOne.linearIndependent
  exact ⟨Module.Basis.mk hi (twSpan cs v vi unitPair).ge,
    fun w => Module.Basis.mk_apply hi _ w⟩

end ParabolicHeckeLocal
