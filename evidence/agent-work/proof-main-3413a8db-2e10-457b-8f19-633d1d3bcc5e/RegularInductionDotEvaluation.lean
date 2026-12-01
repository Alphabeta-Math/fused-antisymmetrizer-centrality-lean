import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.HeckeStandardBasisMultiplication
import FusedCentrality.ParabolicSymmetrizer
import FusedCentrality.ParabolicAntisymmetrizer

set_option maxHeartbeats 2000000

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

theorem RegularInductionDotEvaluation : (
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let P := TauCeti.fiberSubgroup (fun x : Fin m =>
      (Equiv.symm (finSigmaFinEquiv (n := k)) x).1)
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let J : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strand i) < r ↔
          Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let WI := CoxeterSystem.parabolic cs I
      let WJ := CoxeterSystem.parabolic cs J
      let a := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I
        (-(↑(q⁻¹) : R))
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      letI : Fintype ↥WI := Fintype.ofFinite ↥WI
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ CoxeterSystem.length cs (Subtype.val p) • Tw (Subtype.val p))
      let A := MonoidAlgebra R W
      let basis := MonoidAlgebra.of R W
      let admissible := fun (K : Subgroup W) (g : W) =>
        ∀ j : ↥K, Commute (Subtype.val j) g
      let dot := fun (K : Subgroup W) (g : {g : W // admissible K g}) =>
        LinearMap.mulRight A (basis (Subtype.val g))
      let regularLabel : W → {g : W // admissible (⊥ : Subgroup W) g} :=
        fun g => ⟨g, fun j => by
          have hj : (j : W) = 1 := Subgroup.mem_bot.mp j.property
          exact hj.symm ▸ Commute.one_left g⟩
      let regularDot := fun g : W => dot (⊥ : Subgroup W) (regularLabel g)
      let sign := fun w : W => ((↑(Equiv.Perm.sign w) : Int) : R)
      let heckeCoupon := LinearMap.mulRight H
      let braidCoupon := fun w : W => heckeCoupon (Tw w)
      let eCoupon := heckeCoupon e
      let eImage := LinearMap.range eCoupon
      (∀ (K : Subgroup W) (g : {g : W // admissible K g}) (b : MonoidAlgebra R ↥K) (x : A),
        let includeK := MonoidAlgebra.mapDomainAlgHom R R (Subgroup.subtype K)
        dot K g (x * includeK b) = dot K g x * includeK b) ∧
      (∀ (g : W) (x : A), regularDot g x = x * basis g) ∧
      (∀ (n : Nat) (g : Fin n → W) (c : Fin n → R),
        Finset.sum Finset.univ (fun i => c i • regularDot (g i)) =
          LinearMap.mulRight A (Finset.sum Finset.univ (fun i => c i • basis (g i)))) ∧
      (∀ labels : List A,
        List.foldl (fun f b =>
          LinearMap.comp
            (Finsupp.sum (MonoidAlgebra.coeff b) (fun g c => c • regularDot g)) f)
          (LinearMap.id : A →ₗ[A] A) labels =
          LinearMap.mulRight A (List.prod labels)) ∧
      (∀ w : ↥WI,
        (∃ g : {g : W // admissible WJ g}, Subtype.val g = Subtype.val w) ↔
          ∀ j : ↥WJ, Commute (Subtype.val j) (Subtype.val w)) ∧
      (3 ≤ r → ∃ w : ↥WI, ∃ j : ↥WJ, ¬ Commute (Subtype.val j) (Subtype.val w)) ∧
      (q = 1 →
        QP = (Nat.card ↥P : R) ∧
        ∃ (hP : IsUnit (Nat.card ↥P : R)) (specialize : H ≃ₐ[R] A),
          (∀ w : W, specialize (Tw w) = basis w) ∧
          Finset.sum Finset.univ (fun w : ↥WI => sign (Subtype.val w) • regularDot (Subtype.val w)) =
            LinearMap.mulRight A (specialize a) ∧
          (↑((IsUnit.unit hP)⁻¹) : R) • Finset.sum Finset.univ
            (fun p : ↥P => regularDot (Subtype.val p)) =
            LinearMap.mulRight A (specialize e)) ∧
      (IsIdempotentElem e ∧
        LinearMap.comp (Submodule.subtype eImage) (LinearMap.rangeRestrict eCoupon) = eCoupon ∧
        LinearMap.comp (LinearMap.rangeRestrict eCoupon) (Submodule.subtype eImage) =
          (LinearMap.id : eImage →ₗ[H] eImage)) ∧
      (q ≠ 1 →
        (∀ (w : W) (x : H), braidCoupon w x = x * Tw w) ∧
        ∀ (K : Set (Fin (m - 1))) (c : H),
          let B := TauCeti.TypeAHeckeAlgebra.parabolic q K
          (∀ (b : B) (x : H), heckeCoupon c (x * (b : H)) = heckeCoupon c x * (b : H)) ↔
            ∀ b : B, Commute (b : H) c)
) :=
(by
  classical
  -- Manuscript §2, pp. 2–3 is the source of this endpoint. The supplied
  -- defect report returned HTTP 404 in the translation and proof checks.
  -- https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects
  -- Retain the manuscript's displayed evaluations and eligibility conditions.
  intro R _ q N r hr k hk m W P qInteger QP hQP H cs Tw I J WI WJ a e A basis admissible dot regularLabel
    regularDot sign heckeCoupon braidCoupon eCoupon eImage
  have plain {ι : Type} (s : Finset ι) (g : ι → W) (c : ι → R) :
      (∑ i ∈ s, c i • regularDot (g i)) =
        LinearMap.mulRight A (∑ i ∈ s, c i • basis (g i)) :=
    RegularInductionDotsLocal.sum_mulRight s g c
  have labels (b : A) :
      b.coeff.sum (fun g c => c • regularDot g) = LinearMap.mulRight A b :=
    RegularInductionDotsLocal.sum_coeff_mulRight b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Manuscript §2, regular induction. Each label is eligible separately.
    -- Extend from the included subgroup monomials to an arbitrary coefficient sum.
    intro K g b x includeK
    have comm : Commute (includeK b) (basis g.1) := by
      induction b using MonoidAlgebra.induction_on with
      | of j =>
        have hj : includeK (MonoidAlgebra.of R ↥K j) = basis (j : W) := by
          simp [includeK, basis, MonoidAlgebra.of_apply]
        rw [hj]
        exact (g.property j).map basis
      | add b c hb hc =>
        rw [map_add]
        exact hb.add_left hc
      | smul c b hb =>
        rw [map_smul]
        exact hb.smul_left c
    change (x * includeK b) * basis g.1 = (x * basis g.1) * includeK b
    rw [mul_assoc, comm.eq, mul_assoc]
  · intro g x
    rfl
  · intro n g c
    exact plain Finset.univ g c
  · -- Bottom-to-top stacking composes the next right multiplier on the
    -- left of the previous map, so the label product is in list order.
    intro bs
    simp_rw [labels]
    have hfold (l : List A) (b : A) :
        List.foldl (fun f c => (LinearMap.mulRight A c).comp f)
          (LinearMap.mulRight A b) l = LinearMap.mulRight A (b * l.prod) := by
      induction l generalizing b with
      | nil => simp
      | cons c l ih =>
        rw [List.foldl_cons, RegularInductionDotsLocal.stack_mulRight b c,
          ih, List.prod_cons, mul_assoc]
    simpa [LinearMap.mulRight_one] using hfold bs 1
  · intro w
    constructor
    · rintro ⟨g, heq⟩
      exact heq ▸ g.property
    · intro hw
      exact ⟨⟨w.1, hw⟩, rfl⟩
  · intro hr3
    have hrm : r ≤ m := by
      calc
        r = ∑ _i : Fin r, 1 := by simp
        _ ≤ ∑ i, k i := Finset.sum_le_sum (fun i _ => hk i)
    have hm : 3 ≤ m := hr3.trans hrm
    let i : Fin (m - 1) := ⟨0, by omega⟩
    let j : Fin (m - 1) := ⟨1, by omega⟩
    have hi : i ∈ I := by
      change 1 < r
      omega
    have hj : j ∈ J := by
      change (1 < r ↔ 2 < r)
      omega
    exact ⟨⟨cs.simple i, cs.simple_mem_parabolic hi⟩,
      ⟨cs.simple j, cs.simple_mem_parabolic hj⟩,
      fun h => RegularInductionDotsLocal.adjacent_not_commute hm h.symm⟩
  · -- Specialize the reviewed Hecke algebra at q = 1. The supplied
    -- comparison requires q = q⁻¹, which follows from this equality.
    -- HeckeStandardBasisMultiplication verifies the presentation and basis
    -- formulas. We replay the specialization as an actual algebra equivalence
    -- at the native pins. ParabolicAntisymmetrizer concerns the whole sum in
    -- H_J. That centrality cannot certify the eligibility of individual dots,
    -- so both signed and averaging sums use the trivial source.
    intro hq
    let : Fintype P := Fintype.ofFinite _
    let : Fintype WI := Fintype.ofFinite _
    have hcard : Nat.card P = ∏ i, (k i).factorial :=
      RegularInductionDotsLocal.card_block_parabolic k
    have hQPcard : QP = (Nat.card P : R) := by
      rw [hcard, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro j _
      simp [qInteger, hq]
    let hP : IsUnit (Nat.card P : R) := hQPcard ▸ hQP
    have hu : hQP.unit = hP.unit := by
      apply Units.ext
      rw [hQP.unit_spec, hP.unit_spec, hQPcard]
    have hinv : q = q⁻¹ := by simp [hq]
    let S : H ≃ₐ[R] A := RegularInductionDotsLocal.groupAlgebraEquiv cs hinv
    have hTw (w : W) : S (Tw w) = basis w :=
      RegularInductionDotsLocal.groupAlgebraEquiv_Tw cs hinv w
    refine ⟨hQPcard, hP, S, hTw, ?_, ?_⟩
    · rw [plain Finset.univ (fun w : WI => (w : W)) (fun w => sign w)]
      congr 1
      change (∑ w : WI, sign w • basis w) = S
        (TauCeti.TypeAHeckeAlgebra.parabolicEigenSum cs I (-(↑(q⁻¹) : R)))
      rw [TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_eq_sum]
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro w _
      have hs := RegularInductionDotsLocal.sign_of_length (w : W)
      change sign w • basis w = (-(↑(q⁻¹) : R)) ^ cs.length (w : W) • S (Tw w)
      rw [hTw]
      simp [sign, hs, hq, cs]
    · have havg : S e = (↑(hP.unit⁻¹) : R) • ∑ p : P, basis p := by
        change S ((↑(hQP.unit⁻¹) : R) • ∑ p : P, (q : R) ^ cs.length p.1 • Tw p.1) = _
        simp [hq, hTw, hu]
      have hs : (∑ p : P, regularDot (p : W)) =
          LinearMap.mulRight A (∑ p : P, basis (p : W)) := by
        simpa only [one_smul] using
          plain Finset.univ (fun p : P => (p : W)) (fun _ => (1 : R))
      rw [hs, havg]
      apply LinearMap.ext
      intro x
      change (↑(hP.unit⁻¹) : R) • (x * ∑ p : P, basis p) =
        x * ((↑(hP.unit⁻¹) : R) • ∑ p : P, basis p)
      rw [mul_smul_comm]
  · -- The registered Eq. (3) theorem supplies the idempotence with the
    -- original block sizes and hQP. Restriction and inclusion split its image.
    -- Crampé–Poulain d'Andecy, arXiv:2001.11372v1, proof of Prop. 9.5(1),
    -- calls a generator of a one-dimensional semisimple ideal an idempotent.
    -- At q = 1, (1 - s)^2 = 2(1 - s) in C[S₂]. Eq. (3) uses the actual
    -- unit-normalized averaging element, whose idempotence is proved.
    obtain ⟨he, _⟩ := (ParabolicSymmetrizer R q N hr k hk hQP).2.2
    have hidem : IsIdempotentElem e := he
    refine ⟨hidem, ?_, ?_⟩
    · rfl
    · apply LinearMap.ext
      intro x
      apply Subtype.ext
      obtain ⟨y, hy⟩ := x.property
      change (y * e) = (x : H) at hy
      change (x : H) * e = (x : H)
      rw [← hy, mul_assoc, hidem.eq]
  · -- Hecke braids are operator coupons. Right-linearity across an
    -- algebra action is exactly the indicated commutation test.
    intro _
    refine ⟨fun _ _ => rfl, ?_⟩
    intro K c B
    constructor
    · intro h b
      have hb := h b 1
      change (1 * (b : H)) * c = (1 * c) * (b : H) at hb
      exact (by simpa only [one_mul] using hb : (b : H) * c = c * (b : H))
    · intro h b x
      change (x * (b : H)) * c = (x * c) * (b : H)
      rw [mul_assoc, (h b).eq, mul_assoc])
