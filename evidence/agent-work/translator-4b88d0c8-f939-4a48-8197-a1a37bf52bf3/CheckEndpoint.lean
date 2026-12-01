import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

def HeckeInversionAntiAutomorphism : Prop :=
  ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun b => ((q : R) ^ 2) ^ b)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      ∀ (hQP : IsUnit QP),
        let H := TauCeti.TypeAHeckeAlgebra R q m
        let W := Equiv.Perm (Fin m)
        let cs := TauCeti.permCoxeterSystem m
        let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
        let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
        let P := TauCeti.fiberSubgroup (fun x : Fin m => (blockCoordinates x).1)
        letI : Fintype ↥P := Fintype.ofFinite ↥P
        let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
          Finset.sum Finset.univ (fun p : ↥P =>
            (q : R) ^ CoxeterSystem.length cs (Subtype.val p) • Tw (Subtype.val p))
        let I : Set (Fin (m - 1)) :=
          {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
        let a : H :=
          TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
        ∃ reverse : AlgEquiv R H (MulOpposite H),
          (∀ w : W, reverse (Tw w) = MulOpposite.op (Tw w⁻¹)) ∧
          reverse a = MulOpposite.op a ∧ reverse e = MulOpposite.op e

#check HeckeInversionAntiAutomorphism
