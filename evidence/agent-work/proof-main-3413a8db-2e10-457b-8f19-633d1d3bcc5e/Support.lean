namespace RegularInductionDotsLocal

open TauCeti TauCeti.BraidGroup TauCeti.TypeAHeckeAlgebra MackeyDiagrams

/- Copyright (c) 2026 The Tau Ceti contributors.
   Source body from TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
   at b2350004c40546f72a9ed4f47921b94b9517174e, Apache-2.0.
   The native dependency closure has Basis but no GroupAlgebra olean.
   Replay the comparison locally against the same Basis API. -/
section Specialization
open CoxeterSystem

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)

private noncomputable def toGroupAlgebra (hq : q = q⁻¹) :
    TypeAHeckeAlgebra R q n →ₐ[R] MonoidAlgebra R W :=
  lift (fun i ↦ MonoidAlgebra.single (cs.simple i) 1)
    (fun i ↦ by simp [← hq, MonoidAlgebra.one_def])
    (fun {i j} h ↦ by
      have hb := cs.wordProd_braidWord_eq i j
      simp only [wordProd, braidWord, coxeterMatrixA_eq_three (.inl h),
        coxeterMatrixA_eq_three (.inr h), prod_map_alternatingWord_three] at hb
      simp only [MonoidAlgebra.single_mul_single, one_mul, hb])
    (fun {i j} h ↦ by
      have hb := cs.wordProd_braidWord_eq i j
      simp only [wordProd, braidWord, coxeterMatrixA_eq_two (.inl h),
        coxeterMatrixA_eq_two (.inr h), prod_map_alternatingWord_two] at hb
      simp only [MonoidAlgebra.single_mul_single, one_mul, hb])

private theorem toGroupAlgebra_T (hq : q = q⁻¹) (i : Fin (n - 1)) :
    toGroupAlgebra cs hq (T q i) = MonoidAlgebra.single (cs.simple i) 1 :=
  lift_T _ _ _ _ i

private theorem toGroupAlgebra_Tw (hq : q = q⁻¹) (w : W) :
    toGroupAlgebra cs hq (Tw q cs w) = MonoidAlgebra.single w 1 := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [Tw_wordProd cs hω, map_list_prod, List.map_map]
  simp only [Function.comp_def, toGroupAlgebra_T]
  simpa only [List.map_map, Function.comp_def, MonoidAlgebra.of_apply, wordProd] using
    ((MonoidAlgebra.of R W).map_list_prod (ω.map cs.simple)).symm

private theorem toGroupAlgebra_bijective (hq : q = q⁻¹) :
    Function.Bijective (toGroupAlgebra cs hq) := by
  let e := (basisTw q cs).equiv (MonoidAlgebra.basis W R) (Equiv.refl W)
  have he : (toGroupAlgebra cs hq).toLinearMap = e.toLinearMap := by
    apply (basisTw q cs).ext
    intro w
    calc
      _ = MonoidAlgebra.single w 1 := by simp [toGroupAlgebra_Tw]
      _ = e ((basisTw q cs) w) := by
        simpa only [MonoidAlgebra.basis_apply, Equiv.refl_apply] using
          (Module.Basis.equiv_apply (basisTw q cs) w (MonoidAlgebra.basis W R)
            (Equiv.refl W)).symm
  have hf : ⇑(toGroupAlgebra cs hq) = ⇑e := congrArg DFunLike.coe he
  rw [hf]
  exact e.bijective

/-- At any unit parameter with `q = q⁻¹`, in particular at both `1` and `-1`, the type-A
Hecke algebra is the group algebra of any Coxeter system of the corresponding type.
The generator `T i` maps to `single (cs.simple i) 1` without a sign change. -/
private noncomputable def groupAlgebraEquiv (hq : q = q⁻¹) :
    TypeAHeckeAlgebra R q n ≃ₐ[R] MonoidAlgebra R W :=
  AlgEquiv.ofBijective (toGroupAlgebra cs hq) (toGroupAlgebra_bijective cs hq)

/-- The group-algebra comparison sends `T_w` to the standard basis vector at `w`. -/
@[simp]
private theorem groupAlgebraEquiv_Tw (hq : q = q⁻¹) (w : W) :
    groupAlgebraEquiv cs hq (Tw q cs w) = MonoidAlgebra.single w 1 :=
  toGroupAlgebra_Tw cs hq w

end Specialization

private theorem simple_sign {m : Nat} (i : Fin (m - 1)) :
    Equiv.Perm.sign ((permCoxeterSystem m).simple i) = -1 := by
  rw [permCoxeterSystem_simple, transposition_eq_swap, Equiv.Perm.sign_swap]
  intro h
  have hval := congrArg Fin.val h
  change i.val = i.val + 1 at hval
  omega

private theorem sign_of_length {m : Nat} (w : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign w = (-1) ^ (permCoxeterSystem m).length w := by
  let cs := permCoxeterSystem m
  -- Alphabeta Math, reduced-word independence and length multiplication,
  -- steps 2.1 and 3.1. Step 2.1 gives the reduced-word approach. Here the
  -- target is the multiplicative permutation sign, so neither the Hecke
  -- quadratic step 3.1 nor any generic coefficient parameter is needed.
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  have hword (word : List (Fin (m - 1))) :
      Equiv.Perm.sign (cs.wordProd word) = (-1) ^ word.length := by
    induction word with
    | nil => simp [CoxeterSystem.wordProd]
    | cons i rest ih =>
      rw [cs.wordProd_cons, Equiv.Perm.sign_mul, simple_sign, ih, List.length_cons, pow_succ, mul_comm]
  obtain ⟨word, hred, hw⟩ := cs.exists_isReduced w
  rw [hw, hword, hred.eq]

private theorem card_block_parabolic {r : Nat} (k : Fin r → Nat) :
    Nat.card (TauCeti.fiberSubgroup (fun x : Fin (∑ i, k i) =>
      ((finSigmaFinEquiv (n := k)).symm x).1)) = ∏ i, (k i).factorial := by
  classical
  let z := finSigmaFinEquiv (n := k)
  rw [TauCeti.natCard_fiberSubgroup]
  refine Finset.prod_congr rfl (fun i _ => congrArg Nat.factorial ?_)
  rw [← Fintype.card_subtype]
  let f : {x // (z.symm x).1 = i} ≃ {y : Σ j, Fin (k j) // y.1 = i} :=
    z.symm.subtypeEquiv fun _ => Iff.rfl
  rw [Fintype.card_congr (f.trans (Equiv.sigmaSubtype i)), Fintype.card_fin]

-- In the nontrivial J boundary the first two adjacent transpositions
-- need not commute. The first point distinguishes the two orders.
private theorem adjacent_not_commute {m : Nat} (hm : 3 ≤ m) :
    let i : Fin (m - 1) := ⟨0, by omega⟩
    let j : Fin (m - 1) := ⟨1, by omega⟩
    ¬ Commute ((permCoxeterSystem m).simple i) ((permCoxeterSystem m).simple j) := by
  intro i j h
  have hmid : strand j = strandSucc i := Fin.ext rfl
  have hleft : strand i ≠ strand j := fun hk => by
    have hk' : (0 : Nat) = 1 := congrArg Fin.val hk
    omega
  have hright : strand i ≠ strandSucc j := fun hk => by
    have hk' : (0 : Nat) = 2 := congrArg Fin.val hk
    omega
  have h' := congrArg (fun w : Equiv.Perm (Fin m) => w (strand i)) h.eq
  simp only [permCoxeterSystem_simple, transposition_eq_swap, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne hleft hright, Equiv.swap_apply_left, ← hmid] at h'
  have hval : (1 : Nat) = 2 := congrArg Fin.val h'
  omega

section Drawings

variable {R U : Type*} [CommSemiring R] [Group U]

private def regularStrand (U : Type*) [Group U] :
    ConjEmbedding (⊥ : Subgroup U) (⊤ : Subgroup U) :=
  ConjEmbedding.ofConjugator 1 (fun _ => Subgroup.mem_top _)

private noncomputable def strandCoordinates
    (R U : Type*) [CommSemiring R] [Group U] :
    ((↥(⊤ : Subgroup U)) →₀ R) ≃ₗ[R] MonoidAlgebra R U :=
  (MonoidAlgebra.coeffLinearEquiv R).symm.trans
    (MonoidAlgebra.domCongr R R Subgroup.topEquiv).toLinearEquiv

private theorem strandCoordinates_single (x : ↥(⊤ : Subgroup U)) (c : R) :
    strandCoordinates R U (Finsupp.single x c) =
      MonoidAlgebra.single (Subgroup.topEquiv x) c := by
  change MonoidAlgebra.domCongr R R Subgroup.topEquiv (MonoidAlgebra.single x c) = _
  rw [MonoidAlgebra.domCongr_single]

private theorem strandCoordinates_symm_single (x : U) (c : R) :
    (strandCoordinates R U).symm (MonoidAlgebra.single x c) =
      Finsupp.single (Subgroup.topEquiv.symm x) c := by
  apply (strandCoordinates R U).injective
  rw [LinearEquiv.apply_symm_apply, strandCoordinates_single, MulEquiv.apply_symm_apply]

private noncomputable def singletonDrawing (g : U) (c : R) :
    LabelledDrawing R (.up (regularStrand U)) (.up (regularStrand U)) :=
  DotLabel.upDrawing
    (Finsupp.single (OwnerReuse.regularSourceDot (regularStrand U) (Subgroup.topEquiv.symm g)) c)

-- The owner's source-1 statement is at basis vectors. Extend it to
-- arbitrary vectors by linearity after transporting out of the top subgroup.
private theorem singleton_drawing_eval (g : U) (c : R) (x : MonoidAlgebra R U) :
    strandCoordinates R U ((singletonDrawing g c).interpret.eval.toLinearMap
        ((strandCoordinates R U).symm x)) = c • (x * MonoidAlgebra.of R U g) := by
  let E := strandCoordinates R U
  let f := E.toLinearMap.comp
    ((singletonDrawing g c).interpret.eval.toLinearMap.comp E.symm.toLinearMap)
  have h : f = c • LinearMap.mulRight R (MonoidAlgebra.of R U g) := by
    apply (MonoidAlgebra.basis U R).ext
    intro y
    change E ((singletonDrawing g c).interpret.eval.toLinearMap
      (E.symm (MonoidAlgebra.single y 1))) = c • (MonoidAlgebra.single y 1 * MonoidAlgebra.of R U g)
    rw [strandCoordinates_symm_single]
    unfold singletonDrawing
    rw [OwnerReuse.owner_regular_dot_connection, map_smul, strandCoordinates_single,
      map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul]
  exact congrArg (fun f : MonoidAlgebra R U →ₗ[R] MonoidAlgebra R U => f x) h

private noncomputable def drawingWeight
    (label : DotLabel R (regularStrand U) (regularStrand U)) : MonoidAlgebra R U :=
  label.sum fun d c => MonoidAlgebra.single (Subgroup.topEquiv d.element) c

private theorem drawing_eval
    (label : DotLabel R (regularStrand U) (regularStrand U)) (x : MonoidAlgebra R U) :
    strandCoordinates R U (label.upDrawing.interpret.eval.toLinearMap
        ((strandCoordinates R U).symm x)) = x * drawingWeight label := by
  let E := strandCoordinates R U
  let f := E.toLinearMap.comp (label.upDrawing.interpret.eval.toLinearMap.comp E.symm.toLinearMap)
  have h : f = LinearMap.mulRight R (drawingWeight label) := by
    apply (MonoidAlgebra.basis U R).ext
    intro y
    change E (label.upDrawing.interpret.eval.toLinearMap
      (E.symm (MonoidAlgebra.single y 1))) = MonoidAlgebra.single y 1 * drawingWeight label
    rw [strandCoordinates_symm_single, DotLabel.upDrawing_basis]
    change E ((label.support.val.toList.map _).sum) = _
    rw [Multiset.sum_map_toList]
    change E (∑ d ∈ label.support, label d •
      Finsupp.single (Subgroup.topEquiv.symm y * d.element) 1) = _
    rw [map_sum]
    unfold drawingWeight Finsupp.sum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [map_smul, strandCoordinates_single, map_mul, MulEquiv.apply_symm_apply,
      MonoidAlgebra.single_mul_single, one_mul]
    simp
  exact congrArg (fun f : MonoidAlgebra R U →ₗ[R] MonoidAlgebra R U => f x) h

private noncomputable def drawLabel (b : MonoidAlgebra R U) :
    DotLabel R (regularStrand U) (regularStrand U) :=
  b.coeff.embDomain
    { toFun := fun g => OwnerReuse.regularSourceDot (regularStrand U) (Subgroup.topEquiv.symm g)
      inj' := fun _ _ h => Subgroup.topEquiv.symm.injective (congrArg Dot.element h) }

private theorem drawLabel_weight (b : MonoidAlgebra R U) : drawingWeight (drawLabel b) = b := by
  unfold drawingWeight drawLabel
  rw [Finsupp.sum_embDomain]
  simp only [Function.Embedding.coeFn_mk, OwnerReuse.regularSourceDot,
    MulEquiv.apply_symm_apply, MonoidAlgebra.sum_coeff_single]

-- The owner's ordered label composition determines the weight of a stack.
-- Evaluate first at 1 to identify that weight, then use the evaluation at x.
private theorem stack_mulRight (b c : MonoidAlgebra R U) :
    (LinearMap.mulRight (MonoidAlgebra R U) c).comp
      (LinearMap.mulRight (MonoidAlgebra R U) b) =
      LinearMap.mulRight (MonoidAlgebra R U) (b * c) := by
  let p := drawLabel b
  let q := drawLabel c
  let E := strandCoordinates R U
  have h (x : MonoidAlgebra R U) : x * drawingWeight (p.compose q) = (x * b) * c := by
    calc
      _ = E ((p.compose q).upDrawing.interpret.eval.toLinearMap (E.symm x)) :=
        (drawing_eval _ x).symm
      _ = E (q.upDrawing.interpret.eval.toLinearMap
          (p.upDrawing.interpret.eval.toLinearMap (E.symm x))) := by
        rw [← DotLabel.upDrawing_compose]
        rfl
      _ = _ := by
        rw [← E.symm_apply_apply (p.upDrawing.interpret.eval.toLinearMap (E.symm x))]
        rw [drawing_eval, drawing_eval]
        exact congrArg₂ (fun b c => (x * b) * c) (drawLabel_weight b) (drawLabel_weight c)
  have hw : drawingWeight (p.compose q) = b * c := by simpa only [one_mul] using h 1
  apply LinearMap.ext
  intro x
  exact (h x).symm.trans (congrArg (x * ·) hw)

end Drawings

-- The reviewed maps are left-regular algebra-linear. Compare them
-- pointwise with the owner's R-linear drawing on exactly the given scope.
private theorem sum_mulRight {R G L : Type*} [CommSemiring R] [Group G]
    (s : Finset L) (g : L → G) (c : L → R) :
    let A := MonoidAlgebra R G
    let b := MonoidAlgebra.of R G
    (∑ i ∈ s, c i • LinearMap.mulRight A (b (g i))) =
      LinearMap.mulRight A (∑ i ∈ s, c i • b (g i)) := by
  let d : IndexedDrawing R (.up (regularStrand G)) (.up (regularStrand G)) L :=
    ⟨s, fun i => singletonDrawing (g i) (c i)⟩
  let E := strandCoordinates R G
  apply LinearMap.ext
  intro x
  have h : E (d.eval (E.symm x)) = ∑ i ∈ s, c i • (x * MonoidAlgebra.of R G (g i)) := by
    rw [IndexedDrawing.eval_apply, map_sum]
    exact Finset.sum_congr rfl (fun i _ => singleton_drawing_eval (g i) (c i) x)
  calc
    _ = E (d.eval (E.symm x)) := by
      rw [h, LinearMap.sum_apply]
      rfl
    _ = _ := by
      rw [h]
      simp only [LinearMap.mulRight_apply, Finset.mul_sum, mul_smul_comm]

private theorem sum_coeff_mulRight {R G : Type*} [CommSemiring R] [Group G]
    (b : MonoidAlgebra R G) :
    b.coeff.sum (fun g c => c • LinearMap.mulRight (MonoidAlgebra R G)
      (MonoidAlgebra.of R G g)) = LinearMap.mulRight (MonoidAlgebra R G) b := by
  classical
  rw [Finsupp.sum, sum_mulRight]
  congr 1
  calc
    (∑ g ∈ b.coeff.support, b.coeff g • (MonoidAlgebra.of R G g)) =
        b.coeff.sum (fun g c => MonoidAlgebra.single g c) := by
      apply Finset.sum_congr rfl
      intro g _
      simp [MonoidAlgebra.of_apply]
    _ = b := MonoidAlgebra.sum_coeff_single b

end RegularInductionDotsLocal
