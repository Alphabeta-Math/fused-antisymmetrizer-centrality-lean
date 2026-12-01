import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

#check IsSemisimpleRing.ideal_eq_span_idempotent
#check finrank_eq_one_iff_of_ne_zero'
#check finrank_span_singleton
#check MonoidAlgebra.single_mul_single
#check MonoidAlgebra.induction_on
#check Complex
#check Fin.eq_zero_or_eq_one
#check Equiv.swap_mul_self
#check Submodule.restrictScalars
#check Submodule.coe_smul
#check smul_mul_assoc
#check mul_smul_comm
#check smul_left_injective
#check smul_right_injective
#check Ideal.mul_mem_right
#check Subring.mem_center_iff
#check Submodule.mem_span_singleton
#check Ideal.mem_span_singleton'
#check Module.finrank_congr
#check AddMonoidAlgebra.coeff_sub
example (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
