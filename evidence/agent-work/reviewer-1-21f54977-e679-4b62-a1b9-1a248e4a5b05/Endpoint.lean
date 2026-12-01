import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

set_option autoImplicit false

def reviewedEndpoint : Prop :=
  ∀ (R : Type*) [CommRing R] (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i)
      (_ : IsUnit (Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : R)))),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let block := fun x : Fin m => (blockCoordinates x).1
      let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
      let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
      let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
      let P := TauCeti.fiberSubgroup block
      let J := TauCeti.fiberSubgroup part
      let Counts := {α : Fin r → Nat //
        (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
      let selected := fun (α : Counts) (i : Fin r) =>
        Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
      let balance := fun {U V L : Type} [Group U] [Group V] [Group L]
          (left : L →* U) (right : L →* V) =>
        show Setoid (U × V) from
          { r := fun x y => ∃ l : L, x.1 * left l⁻¹ = y.1 ∧ right l * x.2 = y.2
            iseqv := by
              constructor
              · intro x
                exact ⟨1, by simp, by simp⟩
              · rintro x y ⟨l, hl, hr⟩
                refine ⟨l⁻¹, ?_, ?_⟩
                · rw [← hl]
                  simp [mul_assoc]
                · rw [← hr]
                  simp [← mul_assoc]
              · rintro x y z ⟨l, hl, hr⟩ ⟨l', hl', hr'⟩
                refine ⟨l' * l, ?_, ?_⟩
                · rw [← hl', ← hl]
                  simp [mul_assoc]
                · rw [← hr', ← hr]
                  simp [mul_assoc] }
      let boundary := fun {U V L : Type} [Group U] [Group V] [Group L]
          (left : L →* U) (right : L →* V) (u : U) (v : V) =>
        Finsupp.lmapDomain R R
          (Quotient.map (sa := balance left right) (sb := balance left right)
            (fun x => (u * x.1, x.2 * v))
            (by
              rintro x y ⟨l, hl, hr⟩
              refine ⟨l, ?_, ?_⟩
              · change (u * x.1) * left l⁻¹ = u * y.1
                rw [mul_assoc, hl]
              · change right l * (x.2 * v) = y.2 * v
                rw [← mul_assoc, hr]))
      ∃ d : Counts → W,
        (∀ α : Counts,
          (∀ j : Fin 2, StrictMonoOn (d α) (A j : Set (Fin m))) ∧
          (∀ i : Fin r,
            B i ∩ Finset.map (Equiv.toEmbedding (d α)) (A 0) = selected α i ∧
            B i ∩ Finset.map (Equiv.toEmbedding (d α)) (A 1) = B i \ selected α i)) ∧
        let conjugateJ := fun α : Counts =>
          Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj (d α))) J
        let K := fun α : Counts => P ⊓ conjugateJ α
        let left := fun α : Counts => Subgroup.inclusion (show K α ≤ P from inf_le_left)
        let right := fun α : Counts =>
          MonoidHom.comp
            (MulEquiv.toMonoidHom (MulEquiv.symm
              (MulEquiv.subgroupMap (MulAut.conj (d α)) J)))
            (Subgroup.inclusion (show K α ≤ conjugateJ α from inf_le_right))
        let ambientBalance := balance (MonoidHom.id W) (MonoidHom.id W)
        let summandBalance := fun α : Counts => balance (left α) (right α)
        let whole := Finsupp (Quotient ambientBalance) R
        let summand := fun α : Counts => Finsupp (Quotient (summandBalance α)) R
        letI : DecidableEq Counts := Classical.decEq Counts
        ∃ e : LinearEquiv (RingHom.id R) (DFinsupp summand) whole,
          (∀ (p : P) (j : J) (x : DFinsupp summand),
            e (DFinsupp.mapRange.linearMap
                (fun α => boundary (left α) (right α) p j) x) =
              boundary (MonoidHom.id W) (MonoidHom.id W) (p : W) (j : W) (e x)) ∧
          (∀ (α : Counts) (p : P) (j : J),
            e (DFinsupp.single α
                (Finsupp.single (Quotient.mk (summandBalance α) (p, j)) (1 : R))) =
              Finsupp.single
                (Quotient.mk ambientBalance ((p : W) * d α, (j : W))) (1 : R))

#check reviewedEndpoint
#print axioms reviewedEndpoint
