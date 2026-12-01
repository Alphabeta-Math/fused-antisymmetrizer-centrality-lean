import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def CollisionSimpleIntertwining : Prop :=
  ∀ (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let block := fun x : Fin m => (blockCoordinates x).1
      let part := fun x : Fin m => if Fin.val x < r then (0 : Fin 2) else 1
      let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
      let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
      let P := TauCeti.fiberSubgroup block
      let S := TauCeti.fiberSubgroup (fun x : Fin m =>
        if Fin.val x < r then (Option.none : Option (Fin m)) else Option.some x)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      ∀ (α : {α : Fin r → Nat // (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}),
        let selected := fun i : Fin r =>
          Finset.filter (fun x => Fin.val (blockCoordinates x).2 < Subtype.val α i) (B i)
        ∀ (d : W),
          (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) →
          (∀ i : Fin r,
            B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected i ∧
            B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected i) →
          ∀ (i : Fin r), 2 ≤ Subtype.val α i →
            ∃ (u v : Fin (m - 1)),
              let x := TauCeti.BraidGroup.strand u
              let y := TauCeti.BraidGroup.strandSucc u
              let s := CoxeterSystem.simple cs u
              let t := CoxeterSystem.simple cs v
              x ∈ selected i ∧ y ∈ selected i ∧
              d (TauCeti.BraidGroup.strand v) = x ∧
              d (TauCeti.BraidGroup.strandSucc v) = y ∧
              s ∈ P ∧ t ∈ S ∧ s * d = d * t ∧
              length (s * d) = length s + length d ∧
              length (d * t) = length d + length t

#print axioms CollisionSimpleIntertwining
