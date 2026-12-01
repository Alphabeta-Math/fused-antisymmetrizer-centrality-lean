import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def checkedSurvivingNormSummand : Prop :=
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
        let W := Equiv.Perm (Fin m)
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
        let a : H :=
          TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
        ∀ gamma : W,
          (∀ (x : Fin m) (hx : Fin.val x < r), gamma x = first ⟨Fin.val x, hx⟩) →
          StrictMonoOn gamma {x : Fin m | r ≤ Fin.val x} →
          let Gamma : Units H :=
            IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
          let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
          let part := fun x : Fin m => if Fin.val x < r then (0 : Fin 2) else 1
          let J := TauCeti.fiberSubgroup part
          let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
          ∀ (u : W), u ∈ P → (∀ v : W, v ∈ K → length u ≤ length (u * v)) →
            let d := u * gamma
            let summand := e * Tw d * a * Tw (d⁻¹) * e
            let factored := e * Tw u * Tw gamma * a * Tw (gamma⁻¹) * Tw (u⁻¹) * e
            summand = factored ∧ factored = (q : R) ^ (2 * length u) • X

#print axioms checkedSurvivingNormSummand
