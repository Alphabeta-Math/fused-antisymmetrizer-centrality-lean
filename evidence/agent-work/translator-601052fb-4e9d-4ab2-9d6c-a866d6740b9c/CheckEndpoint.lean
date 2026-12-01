import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

def MatrixUnitHigmanTrace : Prop :=
  ∀ {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    {Λ : Type*} [Fintype Λ] {d : Λ → Type*}
    [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)] [∀ ℓ, Nonempty (d ℓ)]
    (split : A ≃ₐ[K] (∀ ℓ, Matrix (d ℓ) (d ℓ) K))
    (τ : A →ₗ[K] K) (s : Λ → Kˣ),
    (∀ a b : A, τ (a * b) = τ (b * a)) →
    (∀ a : A, (∀ b : A, τ (a * b) = 0) → a = 0) →
    (∀ a : A, τ a = Finset.sum Finset.univ
      (fun ℓ => (↑(s ℓ) : K)⁻¹ * Matrix.trace (split a ℓ))) →
    ∀ {ι : Type*} [Fintype ι] (x y : Module.Basis ι K A),
      (∀ j, τ (x j * y j) = 1) →
      (∀ i j, i ≠ j → τ (x i * y j) = 0) →
      ∀ b : A,
        let C : A := Finset.sum Finset.univ (fun j => x j * b * y j)
        (∀ {κ : Type*} [Fintype κ] (x' y' : Module.Basis κ K A),
          (∀ j, τ (x' j * y' j) = 1) →
          (∀ i j, i ≠ j → τ (x' i * y' j) = 0) →
          C = Finset.sum Finset.univ (fun j => x' j * b * y' j)) ∧
        (∀ ℓ, split C ℓ =
          ((↑(s ℓ) : K) * Matrix.trace (split b ℓ)) • (1 : Matrix (d ℓ) (d ℓ) K))

#check MatrixUnitHigmanTrace
#print axioms MatrixUnitHigmanTrace
