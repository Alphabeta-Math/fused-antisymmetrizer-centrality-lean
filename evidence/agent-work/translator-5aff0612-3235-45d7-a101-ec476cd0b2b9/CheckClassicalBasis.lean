import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
import TauCeti.GroupTheory.Perm.Coxeter

private noncomputable def classicalBasis {R : Type*} [CommRing R] (m : Nat) :
    TauCeti.TypeAHeckeAlgebra R (1 : Rˣ) m ≃ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin m)) :=
  TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv (TauCeti.permCoxeterSystem m) (by simp)

private theorem classicalBasis_Tw {R : Type*} [CommRing R] {m : Nat}
    (w : Equiv.Perm (Fin m)) :
    classicalBasis (R := R) m
      (TauCeti.TypeAHeckeAlgebra.Tw (1 : Rˣ) (TauCeti.permCoxeterSystem m) w) =
      MonoidAlgebra.single w 1 :=
  TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv_Tw (TauCeti.permCoxeterSystem m) (by simp) w

#print axioms classicalBasis_Tw
