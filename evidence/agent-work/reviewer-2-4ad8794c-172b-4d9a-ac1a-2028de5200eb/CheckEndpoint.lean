import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

#check finSigmaFinEquiv_apply
#check TauCeti.mem_fiberSubgroup
#check mem_fixingSubgroup_iff
#check Subgroup.relIndex
#check TauCeti.permCoxeterSystem_length_eq_card_inversion

def reviewedEndpoint : Prop :=
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun t => ((q : R) ^ 2) ^ t)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
      let W := Equiv.Perm (Fin m)
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let firstPoint := fun i : Fin r => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let block := fun x : Fin m => (blockCoordinates x).1
      let P := TauCeti.fiberSubgroup block
      let K := P ⊓ fixingSubgroup W (Set.range firstPoint)
      let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
      let isRepresentative := fun u : W =>
        u ∈ P ∧ ∀ v : W, v ∈ K → length u ≤ length (u * v)
      letI : DecidablePred isRepresentative := Classical.decPred isRepresentative
      let representatives := Finset.filter isRepresentative (Finset.univ : Finset W)
      let weightedIndex := Finset.sum representatives (fun u => (q : R) ^ (2 * length u))
      let β := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      weightedIndex = β ∧
        Subgroup.relIndex K P = Finset.prod Finset.univ k ∧
        ((q : R) = 1 → weightedIndex = (Subgroup.relIndex K P : R))
