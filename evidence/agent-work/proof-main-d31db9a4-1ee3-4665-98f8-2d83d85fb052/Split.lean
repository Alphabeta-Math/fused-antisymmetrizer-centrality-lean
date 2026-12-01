import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.MinimalKernelSpectrum
import FusedCentrality.ParabolicSymmetrizer
namespace MinimalGeneration

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup TauCeti.YoungTableau
open MinimalSpectrum
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

private theorem matrix_rho (reg : Regular q) (n : ℕ) (lam : Nat.Partition n) (x : H q n) :
    Matrix.toLin' (split q reg n x lam) = rho q reg n lam x := by
  rw [seminormalPiEquiv_apply]
  apply Matrix.toLin'_toMatrix'

/-- A nonzero entry of a matrix component in the kernel forces its block identity
into the kernel, by multiplication with matrix units. -/
private theorem block_identity_killed {I : Type*} {J : I → Type*} [∀ a, Fintype (J a)]
    [∀ a, DecidableEq (J a)] [DecidableEq I] {S : Type*} [Ring S]
    (f : (∀ a : I, Matrix (J a) (J a) K) →+* S)
    (x : ∀ a : I, Matrix (J a) (J a) K) (hx : f x = 0)
    (a : I) (ha : x a ≠ 0) :
    f (Pi.single a (1 : Matrix (J a) (J a) K)) = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, x a i j ≠ 0 := by
    by_contra! h
    exact ha (Matrix.ext h)
  have hd (t : J a) : f (Pi.single a (Matrix.single t t (1 : K))) = 0 := by
    have he :
        Pi.single a (Matrix.single t t (1 : K)) =
          Pi.single a (Matrix.single t i (x a i j)⁻¹) * x *
            Pi.single a (Matrix.single j t (1 : K)) := by
      rw [← Pi.single_mul_left, ← Pi.single_mul, Matrix.single_mul_mul_single,
        inv_mul_cancel₀ hij, one_mul]
    rw [he, map_mul, map_mul, hx, mul_zero, zero_mul]
  rw [← Matrix.sum_single_one, Pi.single_sum, map_sum]
  exact Finset.sum_eq_zero (fun t _ => hd t)

end
end MinimalGeneration
