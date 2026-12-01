section
open MulOpposite TauCeti.TypeAHeckeAlgebra

private def finiteHeckeReverseHom {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    TauCeti.TypeAHeckeAlgebra R q n →ₐ[R] (TauCeti.TypeAHeckeAlgebra R q n)ᵐᵒᵖ := by
  -- Alphabeta Math step 1.1 reverses words in the free presentation.
  -- https://alphabetamath.cc/item/lem-hh-hecke-anti-involution-bar-and-normalization
  -- Use the finite type-A quotient lift into the opposite algebra to check
  -- the same descent. Squares and length-three braids are palindromic.
  -- Reversing a distant relation exchanges its sides.
  refine lift (fun i => op (T q i)) ?_ ?_ ?_
  · intro i
    exact unop_injective (T_mul_self i)
  · intro i j hij
    apply unop_injective
    change T q i * (T q j * T q i) = T q j * (T q i * T q j)
    simpa only [mul_assoc] using T_braid (q := q) (Or.inl hij)
  · intro i j hij
    exact unop_injective ((commute_T (q := q) (Or.inl hij)).eq.symm)

private theorem finiteHeckeReverseHom_T {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ)
    (i : Fin (n - 1)) : finiteHeckeReverseHom q n (T q i) = op (T q i) := by
  unfold finiteHeckeReverseHom
  exact lift_T _ _ _ _ i

private def finiteHeckeReverseEquiv {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    TauCeti.TypeAHeckeAlgebra R q n ≃ₐ[R] (TauCeti.TypeAHeckeAlgebra R q n)ᵐᵒᵖ := by
  -- Step 1.1 also checks that reversing twice is the identity.
  -- The finite presentation's hom_ext checks this on its generators.
  let f := finiteHeckeReverseHom q n
  let g := AlgHom.opComm f
  have hleft : g.comp f = AlgHom.id R _ := by
    apply hom_ext
    intro i
    change g (f (T q i)) = T q i
    rw [finiteHeckeReverseHom_T]
    change unop (f (T q i)) = T q i
    rw [finiteHeckeReverseHom_T, unop_op]
  refine AlgEquiv.ofAlgHom f g ?_ hleft
  apply AlgHom.ext
  intro x
  apply unop_injective
  change g (f (unop x)) = unop x
  exact DFunLike.congr_fun hleft (unop x)

private theorem finiteHeckeReverseEquiv_Tw {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ}
    {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    finiteHeckeReverseEquiv q n (Tw q cs w) = op (Tw q cs w⁻¹) := by
  -- Step 1.1 computes the image using a reversed reduced expression.
  -- The checked Coxeter reversal lemma establishes reducedness at w⁻¹.
  obtain ⟨word, hword, rfl⟩ := cs.exists_isReduced w
  change finiteHeckeReverseHom q n (Tw q cs (cs.wordProd word)) =
    op (Tw q cs (cs.wordProd word)⁻¹)
  rw [← cs.wordProd_reverse, Tw_wordProd cs hword, Tw_wordProd cs hword.reverse]
  apply unop_injective
  rw [unop_map_list_prod, unop_op, List.map_map, List.map_reverse]
  have hgen : (unop ∘ finiteHeckeReverseHom q n) ∘ T q = T q := by
    funext i
    exact congrArg unop (finiteHeckeReverseHom_T q n i)
  rw [hgen]

private theorem heckeWeightedSubgroupSum_reverse {R : Type*} [CommRing R] (q : Rˣ) {n : ℕ}
    {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
    (P : Subgroup W) [Fintype P] (weight : R) :
    finiteHeckeReverseEquiv q n (∑ p : P, weight ^ cs.length (p : W) • Tw q cs (p : W)) =
      op (∑ p : P, weight ^ cs.length (p : W) • Tw q cs (p : W)) := by
  -- Manuscript §1, Eqs. (3)–(4), and §4, Lemma 4.1.
  -- Reindex by inversion in the subgroup. Length inversion preserves the
  -- coefficients for both choices of weight, over the given ring R.
  have unop_apply (x : (TauCeti.TypeAHeckeAlgebra R q n)ᵐᵒᵖ) :
      (opLinearEquiv R).symm x = unop x := rfl
  apply (opLinearEquiv R).symm.injective
  simp only [map_sum, map_smul, finiteHeckeReverseEquiv_Tw]
  simp only [unop_apply, unop_op]
  refine Fintype.sum_equiv (Equiv.inv P) _ _ ?_
  intro p
  change weight ^ cs.length (p : W) • Tw q cs (p : W)⁻¹ =
    weight ^ cs.length (p : W)⁻¹ • Tw q cs (p : W)⁻¹
  rw [cs.length_inv]

end
