import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

def inspectedEndpoint : Prop :=
  ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let W := Equiv.Perm (Fin m)
    let cs := TauCeti.permCoxeterSystem m
    let length := CoxeterSystem.length cs
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
    ∀ gamma : W,
      (∀ (x : Fin m) (hx : Fin.val x < r), gamma x = first ⟨Fin.val x, hx⟩) →
      StrictMonoOn gamma {x : Fin m | r ≤ Fin.val x} →
      let Gamma : Units H :=
        IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
      (↑(Gamma⁻¹) : H) - Tw (gamma⁻¹) ∈
        Submodule.span R (Tw '' {v : W | length v < length gamma})

#check finSigmaFinEquiv_apply
#check Equiv.Perm.mul_apply
#check TauCeti.TypeAHeckeAlgebra.Tw_wordProd
#check TauCeti.TypeAHeckeAlgebra.basisTw
#check TauCeti.TypeAHeckeAlgebra.isUnit_Tw
#check IsUnit.unit_spec
