import Mathlib.GroupTheory.DoubleCoset
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

def checkedEndpoint : Prop :=
  ∀ (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let block := fun x : Fin m => (blockCoordinates x).1
      let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
      let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
      let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
      let P := TauCeti.fiberSubgroup block
      let J := TauCeti.fiberSubgroup part
      let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
      let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
        DoubleCoset.mk P J
      let firstRow := fun (w : W) (i : Fin r) =>
        Finset.card (B i ∩ Finset.map (Equiv.toEmbedding w) (A 0))
      let Counts := {α : Fin r → Nat //
        (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
      (∀ α : Counts, (∀ i : Fin r, α.val i ≤ 1) ↔ (∀ i : Fin r, α.val i = 1)) ∧
      ∃ gamma : W,
        (∀ (x : Fin m) (hx : x.val < r),
          gamma x = finSigmaFinEquiv (n := k) ⟨⟨x.val, hx⟩, ⟨0, hk ⟨x.val, hx⟩⟩⟩) ∧
        (∀ j : Fin 2, StrictMonoOn gamma (A j : Set (Fin m))) ∧
        (∀ w : W, doubleCoset w = doubleCoset gamma ↔ ∀ i : Fin r, firstRow w i ≤ 1) ∧
        (∀ w : W, doubleCoset w = doubleCoset gamma →
          length gamma ≤ length w ∧ (length w = length gamma → w = gamma))
