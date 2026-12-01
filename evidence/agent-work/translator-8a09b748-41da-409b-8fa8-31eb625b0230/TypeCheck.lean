import TauCeti.GroupTheory.Perm.Coxeter
theorem TypeACoxeterPresentationAndLength :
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
  := by
  intro n _
  let cs := (CoxeterMatrix.A (n - 1)).toCoxeterSystem
  let ps := TauCeti.permCoxeterSystem n
  let φ := ps.mulEquiv.symm
  have hmap : cs.map φ = ps := by
    apply CoxeterSystem.ext
    apply MulEquiv.ext
    intro g
    rfl
  have hlength (w : (CoxeterMatrix.A (n - 1)).Group) :
      cs.length w =
        Finset.card (Finset.filter
          (fun p : Fin n × Fin n => p.1 < p.2 ∧ φ w p.2 < φ w p.1) Finset.univ) := by
    rw [← CoxeterSystem.length_map cs φ w, hmap]
    exact TauCeti.permCoxeterSystem_length_eq_card_inversion (φ w)
  refine ⟨φ, ?_, hlength, ?_⟩
  · intro i
    exact TauCeti.permCoxeterSystem_simple i
  · intro word
    change cs.length (cs.wordProd word) = word.length ↔ _
    rw [hlength]
    exact eq_comm
#print axioms TypeACoxeterPresentationAndLength
