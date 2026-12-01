import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

set_option autoImplicit false

def auditSurvivingParabolicIntersection : Prop :=
  ∀ (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let firstPoint := fun i : Fin r => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let block := fun x : Fin m => (blockCoordinates x).1
      let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
      let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
      let P := TauCeti.fiberSubgroup block
      let J := TauCeti.fiberSubgroup part
      let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
      let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
        DoubleCoset.mk P J
      let isMinimum := fun (L : Subgroup W) (u : W) =>
        ∀ v : W, v ∈ L → length u ≤ length (u * v)
      ∃ gamma : W,
        (∀ (x : Fin m) (hx : x.val < r), gamma x = firstPoint ⟨x.val, hx⟩) ∧
        (∀ j : Fin 2, StrictMonoOn gamma (A j : Set (Fin m))) ∧
        let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
        K = P ⊓ fixingSubgroup W (Set.range firstPoint) ∧
        (∀ d : W, (doubleCoset d = doubleCoset gamma ∧ isMinimum J d) ↔
          ∃ u : W, u ∈ P ∧ isMinimum K u ∧ d = u * gamma) ∧
        ∀ u : W, u ∈ P → isMinimum K u →
          length (u * gamma) = length u + length gamma
