import Mathlib.RingTheory.Idempotents
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def auditEndpoint : Prop :=
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let P := TauCeti.fiberSubgroup block
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      (∀ i : Fin (m - 1), CoxeterSystem.simple cs i ∈ P →
        T i * e = (q : R) • e ∧ e * T i = (q : R) • e) ∧
      (∀ p : Equiv.Perm (Fin m), p ∈ P →
        Tw p * e = (q : R) ^ length p • e ∧
        e * Tw p = (q : R) ^ length p • e) ∧
      ∃ he : IsIdempotentElem e,
        (Subtype.val (1 : IsIdempotentElem.Corner he) : H) = e

#check finSigmaFinEquiv_apply
#check TauCeti.mem_fiberSubgroup
#check TauCeti.permCoxeterSystem_simple
#check TauCeti.permCoxeterSystem_length_eq_card_inversion
#check Subsemigroup.mem_corner_iff
#check TauCeti.TypeAHeckeAlgebra.basisTw
#check TauCeti.TypeAHeckeAlgebra.Tw_simple

section
variable {A : Type*} [Ring A] {e : A} (he : IsIdempotentElem e)

theorem auditCornerCarrier (x : A) :
    x ∈ Subsemigroup.corner e ↔ ∃ y : A, e * y * e = x := Iff.rfl

theorem auditCornerUnit :
    (Subtype.val (1 : IsIdempotentElem.Corner he) : A) = e := rfl
end
