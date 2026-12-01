import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def MackeyCollisionCancellation : Prop :=
  ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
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
      let J := TauCeti.fiberSubgroup part
      let inDoubleCoset := fun (L K : Subgroup W) (d w : W) =>
        ∃ p ∈ L, ∃ j ∈ K, w = p * d * j
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      ∀ (hQP : IsUnit QP),
        let H := TauCeti.TypeAHeckeAlgebra R q m
        let cs := TauCeti.permCoxeterSystem m
        let length := CoxeterSystem.length cs
        let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
        letI : Fintype ↥P := Fintype.ofFinite ↥P
        let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
          Finset.sum Finset.univ (fun p : ↥P =>
            (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
        let I : Set (Fin (m - 1)) :=
          {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
        let a : H :=
          TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
        let Counts := {α : Fin r → Nat //
          (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
        ∀ (α : Counts) (d : W),
          let selected := fun i : Fin r =>
            Finset.filter (fun x => Fin.val (blockCoordinates x).2 < Subtype.val α i) (B i)
          (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) →
          (∀ i : Fin r,
            B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected i ∧
            B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected i) →
          (∃ i : Fin r, 2 ≤ Subtype.val α i) →
          (∀ w : W, inDoubleCoset P J d w →
            e * Tw w * a = 0) ∧
          (∀ v : W, inDoubleCoset J P d⁻¹ v →
            a * Tw v * e = 0)
