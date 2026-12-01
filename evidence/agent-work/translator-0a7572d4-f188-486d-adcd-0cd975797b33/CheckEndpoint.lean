import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

noncomputable def ClassicalSubsetSandwich : Prop :=
  ∀ (N : Nat),
    let r := N + 1
    ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let QP := Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex))
      ∀ (hQP : IsUnit QP),
        let m := Finset.sum Finset.univ k
        let W := Equiv.Perm (Fin m)
        let A := MonoidAlgebra Complex W
        let basis := MonoidAlgebra.of Complex W
        let block := fun x : Fin m => (Equiv.symm (_root_.finSigmaFinEquiv (n := k)) x).1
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
        let act := fun (g : W) (S : Finset (Fin m)) => Finset.image (fun x => g x) S
        let collision := fun S : Finset (Fin m) =>
          ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ block x = block y
        let transversal := fun S : Finset (Fin m) =>
          ∀ i : Fin r, ∃! x : Fin m, x ∈ S ∧ block x = i
        let G : Subgroup W := ⊤
        let regular : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup W) G :=
          MackeyDiagrams.ConjEmbedding.ofConjugator (1 : W) (fun _ => Subgroup.mem_top _)
        let subsetLabel : Finset (Fin m) → MackeyDiagrams.DotLabel Complex regular regular :=
          fun S => Finset.sum (supported S) (fun w =>
            Finsupp.single (OwnerReuse.regularSourceDot regular ⟨w, Subgroup.mem_top w⟩) (sign w))
        let totalLabel := Finset.sum subsets subsetLabel
        let transport : (↥G →₀ Complex) ≃ₗ[Complex] A :=
          LinearEquiv.trans
            (Finsupp.domLCongr (R := Complex) (MulEquiv.toEquiv (Subgroup.topEquiv (G := W))))
            (LinearEquiv.symm (MonoidAlgebra.coeffLinearEquiv Complex))
        let toAlgebra : (↥G →₀ Complex) →ₗ[Complex] A := LinearEquiv.toLinearMap transport
        let fromAlgebra : A →ₗ[Complex] (↥G →₀ Complex) :=
          LinearEquiv.toLinearMap (LinearEquiv.symm transport)
        let evaluate : MackeyDiagrams.DotLabel Complex regular regular → A →ₗ[Complex] A :=
          fun label =>
            let drawing := MackeyDiagrams.DotLabel.upDrawing label
            let eval : (↥G →₀ Complex) →ₗ[Complex] (↥G →₀ Complex) :=
              MackeyDiagrams.Biset.Hom.toLinearMap
                (MackeyDiagrams.ScopedDiagram.eval (MackeyDiagrams.LabelledDrawing.interpret drawing))
            LinearMap.comp toAlgebra (LinearMap.comp eval fromAlgebra)
        let compress := fun label =>
          LinearMap.comp (LinearMap.mulRight Complex e)
            (LinearMap.comp (evaluate label) (LinearMap.mulRight Complex e))
        (∀ S ∈ subsets, evaluate (subsetLabel S) = LinearMap.mulRight Complex (A_S S)) ∧
        evaluate totalLabel = LinearMap.mulRight Complex C_r ∧
        (∀ (g : W) (S : Finset (Fin m)), S ∈ subsets →
          basis g * A_S S * basis (g⁻¹) = A_S (act g S)) ∧
        (∀ x : A, Commute C_r x) ∧
        (∀ S ∈ subsets, collision S → e * A_S S * e = 0) ∧
        (∀ S ∈ subsets, ¬ collision S → transversal S) ∧
        (∀ S T : Finset (Fin m), transversal S → transversal T →
          ∃ p : ↥P, act (Subtype.val p) S = T) ∧
        (∀ S ∈ subsets, transversal S →
          e * A_S S * e = X ∧ compress (subsetLabel S) = LinearMap.mulRight Complex X)

#print axioms ClassicalSubsetSandwich
