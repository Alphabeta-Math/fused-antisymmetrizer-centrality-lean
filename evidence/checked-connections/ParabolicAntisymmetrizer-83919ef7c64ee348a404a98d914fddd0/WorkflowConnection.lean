import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic
import TauCeti.GroupTheory.Perm.Coxeter

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem LeanWorkflowCheckedConnection : (
∀ (R : Type _) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let cs := TauCeti.permCoxeterSystem m
    let samePart : Fin m → Fin m → Prop :=
      fun x y => (Fin.val x < r ↔ Fin.val y < r)
    let I : Set (Fin (m - 1)) :=
      {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
    let J : Set (Fin (m - 1)) :=
      {i | samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
    let HJ := TauCeti.TypeAHeckeAlgebra.parabolic q J
    let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
    let signWeight : R := -(↑(q⁻¹) : R)
    let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I signWeight
    (∀ i ∈ I, T i * a = signWeight • a ∧ a * T i = signWeight • a) ∧
    a ∈ HJ ∧ (∀ b : HJ, Commute a (b : H))
) :=
(by
  intro R instR q N r hr k hk m qInteger QP hQP H cs samePart I J HJ T signWeight a
  classical
  have hIJ : I ⊆ J := by
    intro i hi
    change i.val + 1 < r at hi
    change (i.val < r ↔ i.val + 1 < r)
    omega
  have hquad : signWeight * signWeight = ((q : R) - ↑q⁻¹) * signWeight + 1 := by
    simp [signWeight, sub_mul, mul_neg]
  have heig : ∀ i ∈ I, T i * a = signWeight • a ∧ a * T i = signWeight • a := by
    intro i hi
    exact ⟨TauCeti.TypeAHeckeAlgebra.T_mul_parabolicEigenSum cs I hquad hi,
      TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_mul_T cs I hquad hi⟩
  have haI : a ∈ TauCeti.TypeAHeckeAlgebra.parabolic q I :=
    TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_mem_parabolic cs I signWeight
  have haJ : a ∈ HJ := TauCeti.TypeAHeckeAlgebra.parabolic_mono hIJ haI
  refine ⟨heig, haJ, ?_⟩
  intro b
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := R) (s := T '' J)
  · exact b.property
  · rintro _ ⟨j, hj, rfl⟩
    by_cases hji : j ∈ I
    · rw [commute_iff_eq, (heig j hji).2, (heig j hji).1]
    · have hsep : ∀ i ∈ I, i.val + 2 ≤ j.val := by
        intro i hi
        change i.val + 1 < r at hi
        change (j.val < r ↔ j.val + 1 < r) at hj
        change ¬ (j.val + 1 < r) at hji
        omega
      have hja : Commute (T j) a := by
        apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := R) (s := T '' I)
        · exact haI
        · rintro _ ⟨i, hi, rfl⟩
          exact TauCeti.TypeAHeckeAlgebra.commute_T (Or.inr (hsep i hi))
      exact hja.symm
)
