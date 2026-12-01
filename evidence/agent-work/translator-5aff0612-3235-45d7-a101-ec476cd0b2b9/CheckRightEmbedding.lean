import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule

private theorem rightEmbedding_val {W : Type*} [Group W]
    (P J : Subgroup W) (d : W) :
    let conjugateJ := Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J
    let K := P ⊓ conjugateJ
    let right :=
      MonoidHom.comp
        (MulEquiv.toMonoidHom (MulEquiv.symm (MulEquiv.subgroupMap (MulAut.conj d) J)))
        (Subgroup.inclusion (show K ≤ conjugateJ from inf_le_right))
    ∀ k : K, (right k : W) = d⁻¹ * (k : W) * d := by
  intro conjugateJ K right k
  exact MulAut.conj_inv_apply d (k : W)

#print axioms rightEmbedding_val
