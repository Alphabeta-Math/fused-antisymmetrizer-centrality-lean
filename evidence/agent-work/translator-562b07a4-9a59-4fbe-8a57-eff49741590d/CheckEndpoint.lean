import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def CentralRelativeNorm : Prop :=
  ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      IsUnit QP →
      let cs := TauCeti.permCoxeterSystem m
      let samePart : Fin m → Fin m → Prop :=
        fun x y => (Fin.val x < r ↔ Fin.val y < r)
      let J : Set (Fin (m - 1)) := {j |
        samePart (TauCeti.BraidGroup.strand j) (TauCeti.BraidGroup.strandSucc j)}
      let Hj := TauCeti.TypeAHeckeAlgebra.parabolic q J
      let D := CoxeterSystem.IsMinimalCosetRep cs J
      letI : DecidablePred D := Classical.decPred D
      let DJ := Finset.filter D (Finset.univ : Finset (Equiv.Perm (Fin m)))
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      ∀ (c : Hj), (∀ b : Hj, Commute c b) →
        let norm := Finset.sum DJ (fun d => Tw d * c.val * Tw (d⁻¹))
        ∀ h : TauCeti.TypeAHeckeAlgebra R q m, Commute norm h

#print axioms CentralRelativeNorm
