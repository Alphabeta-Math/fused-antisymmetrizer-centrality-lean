import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.GroupTheory.Perm.Parabolic
import FusedCentrality.ParabolicAntisymmetrizer
import Mathlib.FieldTheory.RatFunc.AsPolynomial

noncomputable def SignSchurNormalization : Prop :=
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
      let Tableau := fun (n : Nat) (lam : Nat.Partition n) =>
        TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)
      let row := fun (n : Nat) (lam : Nat.Partition n) =>
        TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
      let split := fun n : Nat =>
        TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
          (fun d hd _ => regular d hd)
      let block := fun (n : Nat) (lam : Nat.Partition n) =>
        LinearMap.comp (LinearMap.proj lam) (AlgEquiv.toLinearMap (split n))
      let trace := fun n : Nat =>
        TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
      let traceB : B →ₗ[K] K :=
        LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid K K))
          (TensorProduct.map (trace r) (trace s))
      let primitive := fun (n : Nat) (lam : Nat.Partition n) =>
        (AlgEquiv.symm (split n)) (Pi.single lam (Matrix.single (row n lam) (row n lam) (1 : K)))
      let primitiveB := fun (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
        TensorProduct.tmul K (primitive r alpha) (primitive s nu)
      let schur := fun (n : Nat) (lam : Nat.Partition n) => (trace n (primitive n lam))⁻¹
      let schurB := fun (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
        (traceB (primitiveB alpha nu))⁻¹
      let epsilon := TauCeti.Nat.Partition.ones r
      let zSign : H r :=
        (AlgEquiv.symm (split r)) (Pi.single epsilon (1 : Matrix (Tableau r epsilon) (Tableau r epsilon) K))
      let signScalar : K := -((q⁻¹ : Units K) : K)
      let csR := TauCeti.permCoxeterSystem r
      let aR : H r := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
        (fun w => signScalar ^ CoxeterSystem.length csR w • TauCeti.TypeAHeckeAlgebra.Tw q csR w)
      let pR : K := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
        (fun w => ((q⁻¹ : Units K) : K) ^ (2 * CoxeterSystem.length csR w))
      let cs := TauCeti.permCoxeterSystem m
      let prefixIndices : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs prefixIndices signScalar
      let minimum := CoxeterSystem.IsMinimalCosetRep cs (TauCeti.blockParabolicSet r s)
      letI : DecidablePred minimum := Classical.decPred minimum
      let D := Finset.filter minimum (Finset.univ : Finset (Equiv.Perm (Fin m)))
      let Tw : Equiv.Perm (Fin m) → H m := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let Z := Finset.sum D (fun d => Tw d * a * Tw (d⁻¹))
      let multiplicity := fun (lam : Nat.Partition m) (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
        Module.finrank K
          (LinearMap.range (Matrix.toLin' (block m lam (inclusion (primitiveB alpha nu)))))
      (∀ i : Fin (r - 1),
        block r epsilon (TauCeti.TypeAHeckeAlgebra.T q i) =
          signScalar • (1 : Matrix (Tableau r epsilon) (Tableau r epsilon) K)) ∧
      aR = pR • zSign ∧
      pR = schur r epsilon ∧
      (∀ (alpha : Nat.Partition r) (nu : Nat.Partition s),
        schurB alpha nu = schur r alpha * schur s nu) ∧
      (∀ lam : Nat.Partition m,
        block m lam Z =
          (schur m lam * Finset.sum Finset.univ (fun nu : Nat.Partition s =>
            (multiplicity lam epsilon nu : K) / schur s nu)) •
            (1 : Matrix (Tableau m lam) (Tableau m lam) K))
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
          (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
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

#print axioms SignSchurNormalization
