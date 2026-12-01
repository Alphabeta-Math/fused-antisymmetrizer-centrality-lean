import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.TensorProduct.Maps
import FusedCentrality.HeckeStandardBasisMultiplication
import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace

noncomputable def HeckeCanonicalTraceDuality : Prop :=
  let traceFacts := fun (K : Type) [Field K] (q : Units K) =>
    let H := fun m : Nat => TauCeti.TypeAHeckeAlgebra K q m
    let Tw := fun m : Nat => TauCeti.TypeAHeckeAlgebra.Tw q (TauCeti.permCoxeterSystem m)
    let τ := fun m : Nat =>
      Module.Basis.coord
        (TauCeti.TypeAHeckeAlgebra.basisTw q (TauCeti.permCoxeterSystem m)) 1
    (∀ m : Nat,
      (∀ w : Equiv.Perm (Fin m), τ m (Tw m w) = if w = 1 then (1 : K) else 0) ∧
      (∀ v w : Equiv.Perm (Fin m),
        τ m (Tw m v * Tw m (w⁻¹)) = if v = w then (1 : K) else 0) ∧
      (∀ x y : H m, τ m (x * y) = τ m (y * x)) ∧
      (∀ x : H m, (∀ y : H m, τ m (x * y) = 0) ↔ x = 0)) ∧
    (∀ r s : Nat,
      let ι : TensorProduct K (H r) (H s) →ₐ[K] H (r + s) :=
        Algebra.TensorProduct.lift
          (TauCeti.TypeAHeckeAlgebra.castAdd K q r s)
          (TauCeti.TypeAHeckeAlgebra.natAdd K q r s)
          (TauCeti.TypeAHeckeAlgebra.commute_castAdd_natAdd (R := K) (q := q))
      LinearMap.comp (τ (r + s)) (AlgHom.toLinearMap ι) =
        LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid K K))
          (TensorProduct.map (τ r) (τ s)))
  (∀ q : Units Complex,
    (∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d = 1 → (q : Complex) ^ 2 = 1) →
    traceFacts Complex q) ∧
  traceFacts (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

example (K : Type) [Field K] (q : Units K) (m : Nat) :
    TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem m) =
      Module.Basis.coord
        (TauCeti.TypeAHeckeAlgebra.basisTw q (TauCeti.permCoxeterSystem m)) 1 :=
  rfl
