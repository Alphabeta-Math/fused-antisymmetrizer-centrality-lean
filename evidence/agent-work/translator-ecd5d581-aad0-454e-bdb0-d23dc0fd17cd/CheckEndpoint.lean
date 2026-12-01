import Mathlib.GroupTheory.DoubleCoset
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

set_option autoImplicit false
set_option maxHeartbeats 2000000

def ParabolicLengthAdditiveDecomposition : Prop :=
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let cs := TauCeti.permCoxeterSystem m
    let length := CoxeterSystem.length cs
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let PIndices : Set (Fin (m - 1)) :=
      {i | block (TauCeti.BraidGroup.strand i) = block (TauCeti.BraidGroup.strandSucc i)}
    let JIndices : Set (Fin (m - 1)) :=
      {i | part (TauCeti.BraidGroup.strand i) = part (TauCeti.BraidGroup.strandSucc i)}
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    let selected := fun (α : Counts) (i : Fin r) =>
      Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
    let cell := fun (w : W) (j : Fin 2) (i : Fin r) =>
      B i ∩ Finset.map (Equiv.toEmbedding w) (A j)
    let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) := DoubleCoset.mk P J
    let K := fun d : W => P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J
    let isMinimum := fun (L : Subgroup W) (u : W) =>
      ∀ v : W, v ∈ L → length u ≤ length (u * v)
    let isFactorization := fun (d w p j : W) =>
      p ∈ P ∧ isMinimum (K d) p ∧ j ∈ J ∧
      w = p * d * j ∧ length w = length p + length d + length j
    P = CoxeterSystem.parabolic cs PIndices ∧
    J = CoxeterSystem.parabolic cs JIndices ∧
    ∃ d : Counts → W,
      (∀ α : Counts,
        (∀ j : Fin 2, StrictMonoOn (d α) (A j : Set (Fin m))) ∧
        (∀ i : Fin r, cell (d α) 0 i = selected α i ∧ cell (d α) 1 i = B i \ selected α i) ∧
        (∀ w : W, doubleCoset w = doubleCoset (d α) ↔
          ∀ i : Fin r, Finset.card (cell w 0 i) = α.val i) ∧
        (∀ w : W, doubleCoset w = doubleCoset (d α) →
          length (d α) ≤ length w ∧ (length w = length (d α) → w = d α)) ∧
        (∀ w : W, doubleCoset w = doubleCoset (d α) →
          ∃ p j : W, isFactorization (d α) w p j) ∧
        (∀ w : W, (doubleCoset w = doubleCoset (d α) ∧ isMinimum J w) ↔
          ∃ u : W, u ∈ P ∧ isMinimum (K (d α)) u ∧
            w = u * d α ∧ length w = length u + length (d α))) ∧
      ∀ (R : Type*) [CommRing R] (q : Units R),
        let qInteger := fun j : Nat =>
          Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
        let QP := Finset.prod Finset.univ (fun i : Fin r =>
          Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
        IsUnit QP →
        let H := TauCeti.TypeAHeckeAlgebra R q m
        let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
        let HP : Subalgebra R H := TauCeti.TypeAHeckeAlgebra.parabolic q PIndices
        let HJ : Subalgebra R H := TauCeti.TypeAHeckeAlgebra.parabolic q JIndices
        let summand : Counts → Submodule R H := fun α =>
          Submodule.span R (Set.image Tw {w : W | doubleCoset w = doubleCoset (d α)})
        (∀ (α : Counts) (w p j : W), isFactorization (d α) w p j →
          Tw w = Tw p * Tw (d α) * Tw j) ∧
        ((q : R) ≠ 1 →
          iSupIndep summand ∧ iSup summand = (⊤ : Submodule R H) ∧
          ∀ (α : Counts) (x : H), x ∈ summand α →
            (∀ a : H, a ∈ HP → a * x ∈ summand α) ∧
            (∀ b : H, b ∈ HJ → x * b ∈ summand α))

#print axioms ParabolicLengthAdditiveDecomposition
#print axioms ParabolicOrbitTableClassification
#print axioms TauCeti.isMinimalCosetRep_blockParabolicSet_iff
#print axioms TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw
#print axioms TauCeti.TypeAHeckeAlgebra.span_image_Tw_parabolic
#print axioms TauCeti.permCoxeterSystem_length_eq_card_inversion

private theorem lengthAdditiveBasisProduct {R : Type _} [CommRing R] (q : Units R)
    {m : Nat} (p d j : Equiv.Perm (Fin m))
    (h : CoxeterSystem.length (TauCeti.permCoxeterSystem m) (p * d * j) =
      CoxeterSystem.length (TauCeti.permCoxeterSystem m) p +
      CoxeterSystem.length (TauCeti.permCoxeterSystem m) d +
      CoxeterSystem.length (TauCeti.permCoxeterSystem m) j) :
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q (TauCeti.permCoxeterSystem m)
    Tw (p * d * j) = Tw p * Tw d * Tw j := by
  let cs := TauCeti.permCoxeterSystem m
  change cs.length (p * d * j) = cs.length p + cs.length d + cs.length j at h
  have hpd : cs.length (p * d) = cs.length p + cs.length d := by
    have h₁ := cs.length_mul_le p d
    have h₂ := cs.length_mul_le (p * d) j
    omega
  have hpdj : cs.length (p * d * j) = cs.length (p * d) + cs.length j := hpd ▸ h
  change TauCeti.TypeAHeckeAlgebra.Tw q cs (p * d * j) =
    TauCeti.TypeAHeckeAlgebra.Tw q cs p * TauCeti.TypeAHeckeAlgebra.Tw q cs d *
      TauCeti.TypeAHeckeAlgebra.Tw q cs j
  rw [← TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw cs hpdj,
    ← TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw cs hpd]

#print axioms lengthAdditiveBasisProduct
