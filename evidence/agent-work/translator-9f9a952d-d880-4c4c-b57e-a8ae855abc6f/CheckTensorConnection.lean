import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

universe u v

private theorem tensorConnection
    {R : Type u} {H : Type v} [CommRing R] [Ring H] [Algebra R H] (B : Subalgebra R H) :
    let F := Finsupp (H × H) Int
    let gen : H × H → F := fun p => Finsupp.single p 1
    let K : AddSubgroup F := AddSubgroup.closure
      {x | (∃ (u u' v : H), x = gen (u + u', v) - gen (u, v) - gen (u', v)) ∨
        (∃ (u v v' : H), x = gen (u, v + v') - gen (u, v) - gen (u, v')) ∨
        (∃ (b : B) (u v : H), x = gen (u * b.val, v) - gen (u, b.val * v))}
    let Tensor := HasQuotient.Quotient F K
    let pure : H → H → Tensor := fun u v => QuotientAddGroup.mk' K (gen (u, v))
    (∀ (u u' v : H), pure (u + u') v = pure u v + pure u' v) ∧
    (∀ (u v v' : H), pure u (v + v') = pure u v + pure u v') ∧
    (∀ (b : B) (u v : H), pure (u * b.val) v = pure u (b.val * v)) := by
  let left : Module B H := Module.compHom H (Subalgebra.val B).toRingHom
  let right : Module (MulOpposite B) H :=
    Module.compHom H (RingHom.op (Subalgebra.val B).toRingHom)
  exact (@ModuleTensorUniversalProperty.{v, v, v, v} B H H
    inferInstance inferInstance inferInstance right left).1

#print axioms tensorConnection
