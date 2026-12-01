import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.TypedHeckeCurlEvaluation
import FusedCentrality.ParabolicLengthAdditiveDecomposition
import FusedCentrality.ParabolicSymmetrizer
import FusedCentrality.BalancedTensorUniversalProperty
import FusedCentrality.ExactParabolicCompression
import FusedCentrality.FusedAntisymmetrizerIdentification

set_option maxHeartbeats 2000000
open scoped BigOperators

private theorem closedMackey_project_mul {R : Type*} [CommRing R] (q : Units R)
    {m : ℕ} (Q : Set (Fin (m - 1)))
    {C : Type*} [DecidableEq C] (tag : Equiv.Perm (Fin m) → C) (c : C)
    (hstep : ∀ i ∈ Q, ∀ w, tag (w * (TauCeti.permCoxeterSystem m).simple i) = tag w) :
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let cs := TauCeti.permCoxeterSystem m
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let project := Module.Basis.constr (TauCeti.TypeAHeckeAlgebra.basisTw q cs) R
      (fun w => if tag w = c then Tw w else 0)
    ∀ (u : H) (b : TauCeti.TypeAHeckeAlgebra.parabolic q Q),
      project (u * b.val) = project u * b.val := by
  open TauCeti.TypeAHeckeAlgebra in
  intro H cs Tw project u b
  have hproject (w : Equiv.Perm (Fin m)) :
      project (Tw w) = if tag w = c then Tw w else 0 := by
    change (Module.Basis.constr (basisTw q cs) R
      (fun w => if tag w = c then Tw w else 0)) (Tw w) = _
    rw [← coe_basisTw (q := q) cs, Module.Basis.constr_basis]
  -- Alphabeta Math's standard-basis proof, step 2.1, supplies the two
  -- generator cases. In the descent case both output terms have the same
  -- double-coset label. This uses no restriction on the parameter.
  -- https://alphabetamath.cc/item/thm-hh-generic-coxeter-hecke-standard-basis
  have hgen (i : Fin (m - 1)) (hi : i ∈ Q) (u : H) :
      project (u * T q i) = project u * T q i := by
    let mul : H →ₗ[R] H := LinearMap.mulRight R (T q i)
    have heq : (project : H →ₗ[R] H).comp mul = mul.comp project := by
      apply (basisTw q cs).ext
      intro w
      simp only [LinearMap.comp_apply, coe_basisTw, mul, LinearMap.mulRight_apply]
      have htag := hstep i hi w
      change tag (w * cs.simple i) = tag w at htag
      change project (Tw w * T q i) = project (Tw w) * T q i
      by_cases hdesc : cs.IsRightDescent w i
      · have hmul : Tw w * T q i =
            ((q : R) - ↑q⁻¹) • Tw w + Tw (w * cs.simple i) :=
          Tw_mul_T_of_isRightDescent cs hdesc
        rw [hmul]
        simp only [map_add, map_smul, hproject, htag]
        split_ifs <;> simp only [hmul, smul_zero, add_zero, zero_mul]
      · have hmul : Tw w * T q i = Tw (w * cs.simple i) :=
          Tw_mul_T_of_not_isRightDescent cs hdesc
        rw [hmul, hproject, hproject, htag]
        split_ifs <;> simp only [hmul, zero_mul]
    exact DFunLike.congr_fun heq u
  have hb : b.val ∈ Algebra.adjoin R (T q '' Q) := by
    rw [← parabolic_def]
    exact b.property
  -- Extend the generator calculation along the actual parabolic adjoin
  -- presentation, as in reduced-word independence, step 4.1.
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  refine Algebra.adjoin_induction (p := fun x _ => ∀ v : H, project (v * x) = project v * x)
    ?_ ?_ ?_ ?_ hb u
  · rintro _ ⟨i, hi, rfl⟩
    exact hgen i hi
  · intro t v
    have hc (x : H) : x * algebraMap R H t = t • x :=
      (Algebra.commutes t x).symm.trans (Algebra.smul_def t x).symm
    rw [hc, hc, map_smul]
  · intro x y hx hy ihx ihy v
    simp only [mul_add, map_add, ihx v, ihy v]
  · intro x y hx hy ihx ihy v
    simp only [← mul_assoc, ihx, ihy]

private theorem closedMackey_shuffle_eq {r m : ℕ} (hrm : r ≤ m)
    (g d : Equiv.Perm (Fin m))
    (hBeforeG : StrictMonoOn g {x : Fin m | x.val < r})
    (hBeforeD : StrictMonoOn d {x : Fin m | x.val < r})
    (hAfterG : StrictMonoOn g {x : Fin m | r ≤ x.val})
    (hAfterD : StrictMonoOn d {x : Fin m | r ≤ x.val})
    (hImage : ∀ y : Fin m, (g.symm y).val < r ↔ (d.symm y).val < r) : g = d := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have sorted (w : Equiv.Perm (Fin (r + l)))
      (hBefore : StrictMonoOn w {x : Fin (r + l) | x.val < r})
      (hAfter : StrictMonoOn w {x : Fin (r + l) | r ≤ x.val}) :
      CoxeterSystem.IsMinimalCosetRep (TauCeti.permCoxeterSystem (r + l))
        (TauCeti.blockParabolicSet r l) w :=
    TauCeti.isMinimalCosetRep_blockParabolicSet_iff.mpr
      ⟨fun i j hij => hBefore i.isLt j.isLt hij,
        fun i j hij => hAfter (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          (Nat.add_lt_add_left hij r)⟩
  exact TauCeti.eq_of_isMinimalCosetRep_blockParabolicSet
    (sorted g hBeforeG hAfterG) (sorted d hBeforeD hAfterD) hImage
#check Finset.sum_fiberwise
#check Finset.sum_fiberwise_of_maps_to
#check Finset.sum_filter
#check LinearMap.sum_apply
#check LinearMap.smul_apply
#check finSigmaFinEquiv_lt_finSigmaFinEquiv_iff
#check TauCeti.TypeAHeckeAlgebra.coe_basisTw
#check BalancedTensorUniversalProperty
#check Equiv.symm_apply_eq
#check Finset.mem_map_equiv
#check Finset.mem_map
#check Finset.sum_comm
