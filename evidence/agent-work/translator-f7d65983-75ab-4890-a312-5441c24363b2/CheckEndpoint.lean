import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def ClassicalParabolicCompression : Prop :=
  ∀ (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
      let QP := Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex))
      ∀ (hQP : IsUnit QP),
        let m := Finset.sum Finset.univ k
        let W := Equiv.Perm (Fin m)
        let A := MonoidAlgebra Complex W
        let basis := MonoidAlgebra.of Complex W
        let block := fun x : Fin m => (Equiv.symm (_root_.finSigmaFinEquiv (n := k)) x).1
        let firstPoint := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
        let P := TauCeti.fiberSubgroup block
        letI : Fintype ↥P := Fintype.ofFinite ↥P
        let e : A := (↑((IsUnit.unit hQP)⁻¹) : Complex) •
          Finset.sum Finset.univ (fun p : ↥P => basis (Subtype.val p))
        let subsets := Finset.powersetCard r (Finset.univ : Finset (Fin m))
        let supported := fun S : Finset (Fin m) =>
          Finset.filter (fun w : W => Equiv.Perm.support w ⊆ S) Finset.univ
        let sign := fun w : W => ((Equiv.Perm.sign w : Int) : Complex)
        let A_S : Finset (Fin m) → A := fun S =>
          Finset.sum (supported S) (fun w => MonoidAlgebra.single w (sign w))
        let C_r : A := Finset.sum subsets A_S
        let initial := Finset.filter (fun x : Fin m => x.val < r) Finset.univ
        let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
        let word : List (Fin (m - 1)) :=
          List.flatMap (fun i : Fin r =>
            List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
              (List.reverse (List.finRange (m - 1)))) (List.finRange r)
        let gamma : W :=
          List.prod (List.map (CoxeterSystem.simple (TauCeti.permCoxeterSystem m)) word)
        let X : A := e * basis gamma * A_S initial * basis (gamma⁻¹) * e
        let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
        let J := TauCeti.fiberSubgroup part
        let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
        let transversal := fun S : Finset (Fin m) =>
          ∀ i : Fin r, ∃! x : Fin m, x ∈ S ∧ block x = i
        letI : DecidablePred transversal := Classical.decPred transversal
        let beta := Finset.prod Finset.univ k
        e * C_r * e = (beta : Complex) • X ∧
        K = P ⊓ _root_.fixingSubgroup W (Set.range firstPoint) ∧
        Subgroup.relIndex K P = beta ∧
        Finset.card (Finset.filter transversal subsets) = beta

#print axioms ClassicalParabolicCompression
