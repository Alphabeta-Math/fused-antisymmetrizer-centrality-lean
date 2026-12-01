import Mathlib.Combinatorics.Young.YoungDiagram

def reviewedEndpoint : Prop :=
  ∀ (N n : Nat) (_ : 2 ≤ N),
    let r := N + 1
    ∀ (_ : r < n) (k : Fin n → Nat),
      let blockSize := fun i : Nat => if h : i < n then k ⟨i, h⟩ else 0
      let blockPrefix := fun a : Nat => Finset.sum (Finset.range a) blockSize
      let rowPrefix := fun (shape : YoungDiagram) (a : Nat) =>
        Finset.sum (Finset.range a) (YoungDiagram.rowLen shape)
      ∀ (_ : Antitone k) (_ : ∀ i : Fin n, 0 < k i) (lam : YoungDiagram),
        YoungDiagram.card lam = blockPrefix n →
        (∀ a : Nat, blockPrefix a ≤ rowPrefix lam a) →
        r ≤ YoungDiagram.colLen lam 0 →
        ∃ mu : YoungDiagram,
          YoungDiagram.card mu = blockPrefix (n - 1) ∧
          (∀ a : Nat, blockPrefix (Nat.min a (n - 1)) ≤ rowPrefix mu a) ∧
          (∀ i : Nat, YoungDiagram.rowLen lam (i + 1) ≤ YoungDiagram.rowLen mu i ∧
            YoungDiagram.rowLen mu i ≤ YoungDiagram.rowLen lam i) ∧
          Finset.card (YoungDiagram.cells lam \ YoungDiagram.cells mu) = blockSize (n - 1) ∧
          r ≤ YoungDiagram.colLen mu 0

#check YoungDiagram.mem_iff_lt_rowLen
#check YoungDiagram.mem_iff_lt_colLen
#check YoungDiagram.card
