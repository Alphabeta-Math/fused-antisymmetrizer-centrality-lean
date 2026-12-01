import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def FusedAntisymmetrizerIdentification : Prop :=
  ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      ∀ (hQP : IsUnit QP),
        let H := TauCeti.TypeAHeckeAlgebra R q m
        let cs := TauCeti.permCoxeterSystem m
        let length := CoxeterSystem.length cs
        let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
        let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
        let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
        let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
        letI : Fintype ↥P := Fintype.ofFinite ↥P
        let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
          Finset.sum Finset.univ (fun p : ↥P =>
            (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
        let I : Set (Fin (m - 1)) :=
          {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
        let S := CoxeterSystem.parabolic cs I
        letI : Fintype ↥S := Fintype.ofFinite ↥S
        let weight := fun w : ↥S => (-(↑(q⁻¹) : R)) ^ length (Subtype.val w)
        let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
        let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
        let word : List (Fin (m - 1)) :=
          List.flatMap (fun i : Fin r =>
            List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
              (List.reverse (List.finRange (m - 1)))) (List.finRange r)
        let braidLift : Units H :=
          List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
        let sourceFused : H := Finset.sum Finset.univ (fun w : ↥S =>
          weight w • (e * (↑braidLift : H) * Tw (Subtype.val w) * (↑(braidLift⁻¹) : H) * e))
        let longestLength := r * (r - 1) / 2
        let laterAntisymmetrizer : H := Finset.sum Finset.univ (fun w : ↥S =>
          let l := length (Subtype.val w)
          ((-1 : R) ^ l * (q : R) ^ (longestLength - l)) • Tw (Subtype.val w))
        let laterFused : H :=
          e * (↑braidLift : H) * laterAntisymmetrizer * (↑(braidLift⁻¹) : H) * e
        ∃ gamma : Equiv.Perm (Fin m),
          (∀ (x : Fin m) (hx : x.val < r), gamma x = first ⟨x.val, hx⟩) ∧
          StrictMonoOn gamma {x : Fin m | r ≤ x.val} ∧
          Tw gamma = (↑braidLift : H) ∧
          let Gamma : Units H :=
            IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
          let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
          sourceFused = X ∧
          laterAntisymmetrizer = (q : R) ^ longestLength • a ∧
          ((∀ h : H, Commute laterFused (e * h * e)) ↔
            (∀ h : H, Commute X (e * h * e)))

#print axioms FusedAntisymmetrizerIdentification
#check TauCeti.TypeAHeckeAlgebra.Tw_wordProd
#check TauCeti.TypeAHeckeAlgebra.isUnit_Tw
#check TauCeti.TypeAHeckeAlgebra.val_unitT
#check TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_eq_sum
#check finSigmaFinEquiv_apply
#print axioms TauCeti.TypeAHeckeAlgebra.Tw_wordProd
#print axioms TauCeti.TypeAHeckeAlgebra.isUnit_Tw
#print axioms TauCeti.TypeAHeckeAlgebra.val_unitT
#print axioms TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_eq_sum
