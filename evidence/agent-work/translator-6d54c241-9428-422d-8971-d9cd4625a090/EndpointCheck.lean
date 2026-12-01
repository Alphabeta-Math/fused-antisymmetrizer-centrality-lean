import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import FusedCentrality.ParabolicAntisymmetrizer

def FirstColumnSignRestriction : Prop :=
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      ∀ (shape : YoungDiagram) (hsize : shape.card = m),
        let V := TauCeti.StandardYoungTableau shape → K
        let ρ := TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
          (fun d hd _ => regular d hd)
        let prefixIndices : Set (Fin (shape.card - 1)) :=
          {i | Fin.val i + 1 < r}
        let signScalar : K := -((q⁻¹ : Units K) : K)
        let a := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q)
          (TauCeti.permCoxeterSystem shape.card) prefixIndices signScalar
        let p := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
          (fun w => ((q⁻¹ : Units K) : K) ^ (2 * (TauCeti.permCoxeterSystem r).length w))
        let signPart : Submodule K V := LinearMap.range (ρ (p⁻¹ • a))
        (shape.colLen 0 < r → signPart = ⊥) ∧
        (shape.colLen 0 = r →
          ∃ (ν : YoungDiagram) (hν : ν.card = m - r),
            (∀ row : Nat, ν.rowLen row = shape.rowLen row - 1) ∧
            let U := TauCeti.StandardYoungTableau ν → K
            let σ := TauCeti.TypeAHeckeAlgebra.seminormalRep q ν
              (fun d hd _ => regular d hd)
            ∃ f : U ≃ₗ[K] signPart,
              let includeSign : U → V := fun u => (f u : V)
              (∀ (i : Fin (shape.card - 1)) (_ : i ∈ prefixIndices) (u : U),
                ρ (TauCeti.TypeAHeckeAlgebra.T q i) (includeSign u) =
                  signScalar • includeSign u) ∧
              (∀ (j : Fin (ν.card - 1)) (u : U),
                ρ (TauCeti.TypeAHeckeAlgebra.T q
                  (⟨r + Fin.val j, by
                    have hj := j.isLt
                    omega⟩ : Fin (shape.card - 1))) (includeSign u) =
                  includeSign (σ (TauCeti.TypeAHeckeAlgebra.T q j) u)))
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

#print axioms FirstColumnSignRestriction
