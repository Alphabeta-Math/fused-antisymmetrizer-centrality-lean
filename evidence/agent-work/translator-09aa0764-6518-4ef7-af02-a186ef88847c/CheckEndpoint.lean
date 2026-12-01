import TauCeti.Algebra.TypeAHeckeAlgebra.Basis
import TauCeti.GroupTheory.Perm.Coxeter


theorem HeckeStandardBasisMultiplication :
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
    let s := CoxeterSystem.simple cs
    let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let c : R := (q : R) - (↑(q⁻¹) : R)
    let length := fun w : Equiv.Perm (Fin m) =>
      Finset.card (Finset.filter
        (fun p : Fin m × Fin m => p.1 < p.2 ∧ w p.2 < w p.1) Finset.univ)
    (∀ i : Fin (m - 1),
      (T i - algebraMap R H (q : R)) * (T i + algebraMap R H (↑(q⁻¹) : R)) = 0 ∧
      T i ^ 2 = 1 + c • T i) ∧
    (∀ i j : Fin (m - 1), (i : Nat) + 1 = j ∨ (j : Nat) + 1 = i →
      T i * T j * T i = T j * T i * T j) ∧
    (∀ i j : Fin (m - 1), (i : Nat) + 2 ≤ j ∨ (j : Nat) + 2 ≤ i →
      T i * T j = T j * T i) ∧
    (∀ (A : Type _) [Ring A] [Algebra R A] (f : Fin (m - 1) → A),
      (∀ i, f i ^ 2 = 1 + c • f i) →
      (∀ i j : Fin (m - 1), (i : Nat) + 1 = j → f i * f j * f i = f j * f i * f j) →
      (∀ i j : Fin (m - 1), (i : Nat) + 2 ≤ j → f i * f j = f j * f i) →
      ∃! F : H →ₐ[R] A, ∀ i, F (T i) = f i) ∧
    (∃ b : Module.Basis (Equiv.Perm (Fin m)) R H, ∀ w, b w = Tw w) ∧
    (∀ word : List (Fin (m - 1)), CoxeterSystem.IsReduced cs word →
      Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
    (∀ (i : Fin (m - 1)) (w : Equiv.Perm (Fin m)),
      (length (s i * w) = length w + 1 → T i * Tw w = Tw (s i * w)) ∧
      (length (s i * w) + 1 = length w → T i * Tw w = Tw (s i * w) + c • Tw w) ∧
      (length (w * s i) = length w + 1 → Tw w * T i = Tw (w * s i)) ∧
      (length (w * s i) + 1 = length w → Tw w * T i = Tw (w * s i) + c • Tw w))
    := by
  intro R instR q N r hr k hk m qInteger QP hQP H cs s T Tw c length
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨TauCeti.TypeAHeckeAlgebra.T_sub_algebraMap_mul_T_add_algebraMap_eq_zero i,
      by simpa only [pow_two, add_comm] using
        (TauCeti.TypeAHeckeAlgebra.T_mul_self (q := q) i)⟩
  · intro i j h
    exact TauCeti.TypeAHeckeAlgebra.T_braid h
  · intro i j h
    exact (TauCeti.TypeAHeckeAlgebra.commute_T h).eq
  · intro A instA alg f hsq hb hd
    have hsq' (i) : f i * f i = c • f i + 1 := by
      simpa only [pow_two, add_comm] using hsq i
    let F := TauCeti.TypeAHeckeAlgebra.lift (q := q) f hsq'
      (fun {i j} hij => hb i j hij) (fun {i j} hij => hd i j hij)
    have hF (i) : F (T i) = f i := TauCeti.TypeAHeckeAlgebra.lift_T _ _ _ _ i
    exact ⟨F, hF, fun G hG => TauCeti.TypeAHeckeAlgebra.hom_ext (fun i => (hG i).trans (hF i).symm)⟩
  · exact ⟨TauCeti.TypeAHeckeAlgebra.basisTw q cs, fun w =>
      congrFun (TauCeti.TypeAHeckeAlgebra.coe_basisTw (q := q) cs) w⟩
  · intro word hword
    exact TauCeti.TypeAHeckeAlgebra.Tw_wordProd cs hword
  · intro i w
    have hlen (v : Equiv.Perm (Fin m)) : CoxeterSystem.length cs v = length v :=
      TauCeti.permCoxeterSystem_length_eq_card_inversion v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      apply TauCeti.TypeAHeckeAlgebra.T_mul_Tw_of_not_isLeftDescent
      exact (CoxeterSystem.not_isLeftDescent_iff cs).2 (by simpa only [hlen] using h)
    · intro h
      have hd := (CoxeterSystem.isLeftDescent_iff cs (w := w) (i := i)).2
        (by simpa only [hlen] using h)
      simpa only [add_comm] using TauCeti.TypeAHeckeAlgebra.T_mul_Tw_of_isLeftDescent cs hd
    · intro h
      apply TauCeti.TypeAHeckeAlgebra.Tw_mul_T_of_not_isRightDescent
      exact (CoxeterSystem.not_isRightDescent_iff cs).2 (by simpa only [hlen] using h)
    · intro h
      have hd := (CoxeterSystem.isRightDescent_iff cs (w := w) (i := i)).2
        (by simpa only [hlen] using h)
      simpa only [add_comm] using TauCeti.TypeAHeckeAlgebra.Tw_mul_T_of_isRightDescent cs hd

#print axioms HeckeStandardBasisMultiplication
