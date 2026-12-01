import Mathlib.GroupTheory.DoubleCoset
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def ParabolicDoubleCosetMatrices : Prop :=
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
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
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    let entry := fun (α : Counts) (j : Fin 2) (i : Fin r) =>
      if j = 0 then α.val i else k i - α.val i
    let selected := fun (α : Counts) (i : Fin r) =>
      Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
    ∃ classify : Equiv (DoubleCoset.Quotient (P : Set W) (J : Set W)) Counts,
      (∀ (w : W) (j : Fin 2) (i : Fin r),
        entry (classify (DoubleCoset.mk P J w)) j i =
          Finset.card (B i ∩ Finset.map (Equiv.toEmbedding w) (A j))) ∧
      ∀ α : Counts, ∃ d : W,
        DoubleCoset.mk P J d = Equiv.symm classify α ∧
        (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) ∧
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected α i ∧
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected α i) ∧
        (∀ w : W, DoubleCoset.mk P J w = DoubleCoset.mk P J d →
          length d ≤ length w ∧ (length w = length d → w = d)) ∧
        let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J
        K = TauCeti.fiberSubgroup (fun x : Fin m => (block x, part (Equiv.symm d x))) ∧
        Nonempty (MulEquiv (↥K)
          (∀ i : Fin r, Equiv.Perm (Fin (α.val i)) × Equiv.Perm (Fin (k i - α.val i))))

#check ParabolicDoubleCosetMatrices
#check DoubleCoset.eq
#check finSigmaFinEquiv_apply
#check TauCeti.fiberSubgroup_map_conj
#check TauCeti.permCoxeterSystem_length_eq_card_inversion
#print axioms ParabolicOrbitTableClassification

#check fun (r : Nat) (k : Fin r → Nat) =>
  let m := Finset.sum Finset.univ k
  let beta : Fin 2 → Nat := fun j => if j = 0 then r else m - r
  fun (hbeta : Finset.sum Finset.univ beta = m) =>
    ((ParabolicOrbitTableClassification m).2 r 2 r k beta k rfl hbeta rfl).2.2.1
