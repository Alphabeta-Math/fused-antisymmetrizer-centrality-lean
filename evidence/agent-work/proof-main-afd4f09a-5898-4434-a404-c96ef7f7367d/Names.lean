import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.MatrixUnitHigmanTrace
import FusedCentrality.HeckeCanonicalTraceDuality
import FusedCentrality.ParabolicLengthAdditiveDecomposition
import FusedCentrality.SplitSymmetricTraceWeights
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
open TauCeti TauCeti.TypeAHeckeAlgebra Equiv.Perm
open scoped TensorProduct
#check HeckeCanonicalTraceDuality
#check SplitSymmetricTraceWeights
#check MatrixUnitHigmanTrace
#check HeckeCanonicalTraceDualityProof.blockProduct
#check Algebra.TensorProduct.comm_tmul
#check Algebra.TensorProduct.congr_tmul
#check Algebra.TensorProduct.piRight_tmul
#check Matrix.single_kronecker_single
#check Matrix.trace_toLin'_eq
#check Matrix.toLinAlgEquiv'
#check IsIdempotentElem.isProj_range
#check MonoidHom.ofInjective
#check Finset.sum_equiv
#check Finset.sum_subtype
#check Fintype.sum_prod_type
#check TensorProduct.ext
#check AlgEquiv.ofBijective
#check Subalgebra.mem_center_iff
#check Subalgebra.coe_mem
#check Matrix.scalar_apply
#check Matrix.smul_one_eq_diagonal
#check Finset.univ_sum_single
#check Module.Basis.sum_repr
#check Module.Basis.reindex_apply
#check LinearMap.mulLeft
#check LinearMap.mulRight
#check LinearMap.mulLeftRight
#check finSumPermHom
#check CoxeterSystem.length_inv
#check RingHom.map_inv
#check map_inv
#print axioms MatrixUnitHigmanTrace
#print axioms SplitSymmetricTraceWeights
#print axioms HeckeCanonicalTraceDuality
