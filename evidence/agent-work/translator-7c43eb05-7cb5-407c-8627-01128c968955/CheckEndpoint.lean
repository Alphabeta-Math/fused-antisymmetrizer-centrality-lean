import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

def RightCosetShuffleDichotomy : Prop :=
  ∀ (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ b : Fin r, 0 < k b),
      let m := Finset.sum Finset.univ k
      let cs := TauCeti.permCoxeterSystem m
      let samePart : Fin m → Fin m → Prop := fun x y => (Fin.val x < r ↔ Fin.val y < r)
      let J : Set (Fin (m - 1)) := {j |
        samePart (TauCeti.BraidGroup.strand j) (TauCeti.BraidGroup.strandSucc j)}
      let D := CoxeterSystem.IsMinimalCosetRep cs J
      ∀ (i : Fin (m - 1)) (d : Equiv.Perm (Fin m)), D d →
        let s := CoxeterSystem.simple cs i
        let a := TauCeti.BraidGroup.strand i
        let b := TauCeti.BraidGroup.strandSucc i
        (∀ (x y : Fin m), x < y → samePart x y → d x < d y) ∧
        (¬ samePart (Equiv.symm d a) (Equiv.symm d b) →
          D (s * d) ∧ s * d ≠ d ∧ s * (s * d) = d) ∧
        (samePart (Equiv.symm d a) (Equiv.symm d b) →
          ∃ j ∈ J,
            let t := CoxeterSystem.simple cs j
            d (TauCeti.BraidGroup.strand j) = a ∧
            d (TauCeti.BraidGroup.strandSucc j) = b ∧
            s * d = d * t ∧
            CoxeterSystem.length cs (s * d) = CoxeterSystem.length cs (d * t) ∧
            CoxeterSystem.length cs (d * t) = CoxeterSystem.length cs d + 1)

#print axioms RightCosetShuffleDichotomy
