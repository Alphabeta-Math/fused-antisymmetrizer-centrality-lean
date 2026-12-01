import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def checkedEndpoint : Prop :=
  ∀ (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i)
      (_ : IsUnit (Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex)))),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let A := MonoidAlgebra Complex W
      let A_S : Finset (Fin m) → A := fun S =>
        Finset.sum
          (Finset.filter (fun w : W => Equiv.Perm.support w ⊆ S) Finset.univ)
          (fun w => MonoidAlgebra.single w ((Equiv.Perm.sign w : Int) : Complex))
      let C_r : A :=
        Finset.sum (Finset.powersetCard r (Finset.univ : Finset (Fin m))) A_S
      ∀ x : A, Commute C_r x

#check checkedEndpoint
