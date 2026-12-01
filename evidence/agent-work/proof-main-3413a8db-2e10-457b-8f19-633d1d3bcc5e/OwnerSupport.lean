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
