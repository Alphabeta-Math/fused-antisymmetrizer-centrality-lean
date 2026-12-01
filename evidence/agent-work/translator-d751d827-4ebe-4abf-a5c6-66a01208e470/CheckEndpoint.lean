import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.GroupTheory.Perm.Parabolic
import FusedCentrality.ParabolicLengthAdditiveDecomposition
import Mathlib.FieldTheory.RatFunc.AsPolynomial

def RelativeNormCharacterFormula : Prop :=
  let endpoint := fun (K : Type) [Field K] (q : Units K)
      (regular : ∀ d : Nat, 0 < d →
        TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
    ∀ (N : Nat) (_ : 2 ≤ N) (s : Nat),
      let r := N + 1
      let m := r + s
      let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
      let B := TensorProduct K (H r) (H s)
      let inclusion : B →ₐ[K] H m :=
        Algebra.TensorProduct.lift
          (TauCeti.TypeAHeckeAlgebra.castAdd K q r s)
          (TauCeti.TypeAHeckeAlgebra.natAdd K q r s)
          (TauCeti.TypeAHeckeAlgebra.commute_castAdd_natAdd (R := K) (q := q))
      let cs := TauCeti.permCoxeterSystem m
      let minimum := CoxeterSystem.IsMinimalCosetRep cs (TauCeti.blockParabolicSet r s)
      letI : DecidablePred minimum := Classical.decPred minimum
      let D := Finset.filter minimum (Finset.univ : Finset (Equiv.Perm (Fin m)))
      let Tw : Equiv.Perm (Fin m) → H m := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let Tableau := fun (n : Nat) (lam : Nat.Partition n) =>
        TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)
      let row := fun (n : Nat) (lam : Nat.Partition n) =>
        TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
      let split := fun n : Nat =>
        TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
          (fun d hd _ => regular d hd)
      let block := fun (n : Nat) (lam : Nat.Partition n) =>
        LinearMap.comp (LinearMap.proj lam) (AlgEquiv.toLinearMap (split n))
      let τ := fun n : Nat =>
        TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
      let τB : B →ₗ[K] K :=
        LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid K K))
          (TensorProduct.map (τ r) (τ s))
      let primitive := fun (n : Nat) (lam : Nat.Partition n) =>
        (AlgEquiv.symm (split n)) (Pi.single lam (Matrix.single (row n lam) (row n lam) (1 : K)))
      let labels := Nat.Partition r × Nat.Partition s
      let primitiveB := fun μ : labels =>
        TensorProduct.tmul K (primitive r μ.1) (primitive s μ.2)
      let blockB := fun μ : labels =>
        LinearMap.comp
          (TensorProduct.lift (Matrix.kroneckerBilinear (R := K) (α := K)))
          (TensorProduct.map (block r μ.1) (block s μ.2))
      let sH := fun lam : Nat.Partition m => (τ m (primitive m lam))⁻¹
      let sB := fun μ : labels => (τB (primitiveB μ))⁻¹
      let multiplicity := fun (lam : Nat.Partition m) (μ : labels) =>
        Module.finrank K
          (LinearMap.range (Matrix.toLin' (block m lam (inclusion (primitiveB μ)))))
      ∀ (c : Subalgebra.center K B) (lam : Nat.Partition m),
        let cScalar := fun μ : labels =>
          let t := (row r μ.1, row s μ.2)
          blockB μ c.val t t
        let norm := Finset.sum D (fun d => Tw d * inclusion c.val * Tw (d⁻¹))
        block m lam norm =
          (sH lam * Finset.sum Finset.univ (fun μ : labels =>
            (multiplicity lam μ : K) * cScalar μ / sB μ)) •
            (1 : Matrix (Tableau m lam) (Tableau m lam) K)
  (∀ (q : Units Complex)
      (hq : (q : Complex) ^ 2 = 1 ∨
        ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
    endpoint Complex q (by
      intro d hd
      rcases hq with h | h
      · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
      · intro hz
        have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
          (pow_ne_zero 2 q.ne_zero) (d : Int)
        rw [hz, mul_zero, zpow_natCast] at hmul
        exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
  endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
    intro d hd hz
    have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
      change TauCeti.TypeAHeckeAlgebra.additiveContent
        ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact sub_eq_zero.mp hmul.symm
    rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
      ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
    have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
      ((RatFunc.algebraMap_injective Complex) hpow)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
    omega)
