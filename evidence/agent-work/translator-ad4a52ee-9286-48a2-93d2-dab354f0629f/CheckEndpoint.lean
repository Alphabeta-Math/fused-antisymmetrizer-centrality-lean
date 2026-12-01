import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

set_option autoImplicit false

noncomputable def RegularInductionDotEvaluation : Prop :=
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

#print axioms RegularInductionDotEvaluation
