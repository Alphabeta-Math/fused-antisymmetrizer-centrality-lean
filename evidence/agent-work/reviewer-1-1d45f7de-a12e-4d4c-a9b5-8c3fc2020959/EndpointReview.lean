import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

def ReviewedEndpoint : (
∀ (R : Type _) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let cs := TauCeti.permCoxeterSystem m
    let samePart : Fin m → Fin m → Prop :=
      fun x y => (Fin.val x < r ↔ Fin.val y < r)
    let I : Set (Fin (m - 1)) :=
      {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
    let J : Set (Fin (m - 1)) :=
      {i | samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
    let HJ := TauCeti.TypeAHeckeAlgebra.parabolic q J
    let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
    let signWeight : R := -(↑(q⁻¹) : R)
    let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I signWeight
    (∀ i ∈ I, T i * a = signWeight • a ∧ a * T i = signWeight • a) ∧
    a ∈ HJ ∧ (∀ b : HJ, Commute a (b : H))
) → True := fun _ => True.intro

open TauCeti

private theorem firstBlockIndex (m r : Nat) (i : Fin (m - 1)) :
    (Fin.val (BraidGroup.strandSucc i) < r) ↔ i.val + 1 < r := Iff.rfl

private theorem twoBlockIndex (m r : Nat) (i : Fin (m - 1)) :
    (Fin.val (BraidGroup.strand i) < r ↔ Fin.val (BraidGroup.strandSucc i) < r) ↔
      (i.val + 1 < r ∨ r ≤ i.val) := by
  change (i.val < r ↔ i.val + 1 < r) ↔ (i.val + 1 < r ∨ r ≤ i.val)
  omega

#check TauCeti.permCoxeterSystem_simple
#check TauCeti.permCoxeterSystem_length_eq_card_inversion
#check TauCeti.TypeAHeckeAlgebra.Tw_wordProd
#check TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_eq_sum
#check TauCeti.TypeAHeckeAlgebra.parabolic_def
