import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import FusedCentrality.ExactParabolicCompression

def MinimalKernelSpectrum : Prop :=
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
      let cs := TauCeti.permCoxeterSystem m
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun n => ((q : K) ^ 2) ^ n)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      let hQP : IsUnit QP := by
        apply isUnit_iff_ne_zero.mpr
        dsimp only [QP]
        refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
        simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
          regular (j + 1) (Nat.succ_pos j)
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H m := (↑((IsUnit.unit hQP)⁻¹) : K) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
            TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
      let prefixIndices : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units (H m) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H m := e * (↑Gamma : H m) * a * (↑(Gamma⁻¹) : H m) * e
      let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let schur := fun (n : Nat) (lam : Nat.Partition n) =>
        let split := TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
          (fun d hd _ => regular d hd)
        let t := TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
        let primitive := (AlgEquiv.symm split) (Pi.single lam (Matrix.single t t (1 : K)))
        (TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
          primitive)⁻¹
      ∀ lam : Nat.Partition m,
        let shape := YoungDiagram.ofPartition lam
        let V := TauCeti.StandardYoungTableau shape → K
        let cast : H m ≃ₐ[K] H shape.card :=
          AlgEquiv.cast (A := H) (Eq.symm (YoungDiagram.card_ofPartition lam))
        let ρ : H m →ₐ[K] Module.End K V :=
          AlgHom.comp (TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
            (fun d hd _ => regular d hd)) (AlgEquiv.toAlgHom cast)
        let corner : Submodule K V := LinearMap.range (ρ e)
        corner ≠ ⊥ →
          shape.colLen 0 ≤ r ∧
          (shape.colLen 0 < r → ∀ v : ↥corner, ρ X (v : V) = 0) ∧
          (shape.colLen 0 = r →
            ∃ nu : Nat.Partition (m - r),
              (∀ row : Nat, (YoungDiagram.ofPartition nu).rowLen row = shape.rowLen row - 1) ∧
              let scalar := schur m lam / (beta * schur (m - r) nu)
              scalar ≠ 0 ∧ ∀ v : ↥corner, ρ X (v : V) = scalar • (v : V))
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

#print axioms MinimalKernelSpectrum
