import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
import OwnerReuse.ParabolicOrbitTableClassification

#check TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv_Tw
#print axioms TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv_Tw
#check TauCeti.mem_fiberSubgroup
#check finSigmaFinEquiv
#check ParabolicOrbitTableClassification

example {G : Type} [Group G] (P J : Subgroup G) (d : G) :=
  let J' := Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J
  let K := P ⊓ J'
  let right := MonoidHom.comp
    (MulEquiv.toMonoidHom (MulEquiv.symm (MulEquiv.subgroupMap (MulAut.conj d) J)))
    (Subgroup.inclusion (show K ≤ J' from inf_le_right))
  show ∀ k : K, (right k : G) = d⁻¹ * (k : G) * d from fun _ => rfl
