import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic

#check
  (show Prop from
    (∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A] [IsSemisimpleRing A]
        (I : Ideal A) [Ideal.IsTwoSided I], Module.finrank K (↥I) = 1 →
        ∀ x : A, x ≠ 0 → Ideal.span ({x} : Set A) = I →
          x ∈ Subring.center A ∧
            ∃ (e : A) (c : K), e ≠ 0 ∧ IsIdempotentElem e ∧ e ∈ Subring.center A ∧
              (∀ f : A, IsIdempotentElem f → f ∈ Subring.center A → f * e = f → f = 0 ∨ f = e) ∧
              c ≠ 0 ∧ x = c • e) ∧
      (let x : MonoidAlgebra Complex (Equiv.Perm (Fin 2)) :=
        1 - MonoidAlgebra.single (Equiv.swap (0 : Fin 2) (1 : Fin 2)) 1
       let I := Ideal.span ({x} : Set (MonoidAlgebra Complex (Equiv.Perm (Fin 2))))
       Ideal.IsTwoSided I ∧ Module.finrank Complex (↥I) = 1 ∧
         x ≠ 0 ∧ x ^ 2 = (2 : Complex) • x ∧ ¬ IsIdempotentElem x)
  )
