import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis

open scoped BigOperators

namespace FusedKernelExploration

/-- The full matrix-unit Casimir acts by the ordinary matrix trace.
The scalar s is the Schur normalization of the dual matrix units. -/
theorem matrixUnitCasimir {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (s : R) :
    (∑ i : ι, ∑ j : ι,
      Matrix.single i j 1 * M * Matrix.single j i s) =
      (s * Matrix.trace M) • (1 : Matrix ι ι R) := by
  simp_rw [Matrix.single_mul_mul_single, one_mul]
  ext a b
  by_cases hab : a = b
  · subst b
    simp [Matrix.single, Matrix.trace, Finset.mul_sum, mul_comm, smul_eq_mul]
  · have hz (x : ι) : ¬ (x = a ∧ x = b) := by
      rintro ⟨ha, hb⟩
      exact hab (ha.symm.trans hb)
    simp [Matrix.single, hab, hz, smul_eq_mul]

/-- The standard matrix units and s-scaled transposed matrix units have
trace pairing s times the Kronecker pairing. -/
theorem traceMatrixUnits {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (i j k l : ι) (s : R) :
    Matrix.trace (Matrix.single i j (1 : R) * Matrix.single k l s) =
      if i = l ∧ j = k then s else 0 := by
  rw [Matrix.trace_single_mul]
  simp [Matrix.single, and_comm, eq_comm]

end FusedKernelExploration

#print axioms FusedKernelExploration.matrixUnitCasimir
#print axioms FusedKernelExploration.traceMatrixUnits
