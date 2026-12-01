import TauCeti.GroupTheory.Perm.Coxeter

def endpoint : Prop :=
  ∀ (n : Nat), 2 ≤ n →
    let M := CoxeterMatrix.A (n - 1)
    let cs := CoxeterMatrix.toCoxeterSystem M
    let invCount := fun σ : Equiv.Perm (Fin n) =>
      Finset.card (Finset.filter
        (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1) Finset.univ)
    ∃ φ : CoxeterMatrix.Group M ≃* Equiv.Perm (Fin n),
      (∀ i : Fin (n - 1),
        φ (CoxeterSystem.simple cs i) =
          Equiv.swap (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)) ∧
      (∀ w : CoxeterMatrix.Group M, CoxeterSystem.length cs w = invCount (φ w)) ∧
      (∀ word : List (Fin (n - 1)), CoxeterSystem.IsReduced cs word ↔
        List.length word = invCount (φ (CoxeterSystem.wordProd cs word)))
