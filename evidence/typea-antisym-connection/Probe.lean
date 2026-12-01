import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic
import TauCeti.GroupTheory.Perm.Coxeter
#check Algebra.commute_of_mem_adjoin_of_forall_mem_commute
#check TauCeti.TypeAHeckeAlgebra.T_mul_parabolicEigenSum
#check TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_mul_T
#check TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_mem_parabolic
#check TauCeti.TypeAHeckeAlgebra.parabolic_mono
#check TauCeti.TypeAHeckeAlgebra.commute_T
#check Commute.symm
#check TauCeti.BraidGroup.strand
#check TauCeti.BraidGroup.strandSucc
example {R : Type*} [CommRing R] (q : Rˣ) :
    (-(↑q⁻¹ : R)) * (-(↑q⁻¹ : R)) = ((q : R) - ↑q⁻¹) * (-(↑q⁻¹ : R)) + 1 := by
  simp [sub_mul, mul_neg]
