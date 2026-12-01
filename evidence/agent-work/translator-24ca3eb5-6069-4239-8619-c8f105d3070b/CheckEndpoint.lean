import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

def SplitSymmetricTraceWeights : Prop :=
∀ {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    {Λ : Type*} [Fintype Λ] {d : Λ → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    (split : A ≃ₐ[K] (∀ i, Matrix (d i) (d i) K))
    (τ : A →ₗ[K] K),
    (∀ a b : A, τ (a * b) = τ (b * a)) →
    (∀ a : A, (∀ b : A, τ (a * b) = 0) → a = 0) →
    ∃ s : Λ → Kˣ, ∀ a : A,
      τ a = Finset.sum Finset.univ
        (fun i => (↑(s i) : K)⁻¹ * Matrix.trace (split a i))

#print axioms SplitSymmetricTraceWeights
