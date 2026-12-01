import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

def ReviewedHeckeEndpoint
    (_ : (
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
    )) : True := True.intro

set_option pp.universes true in
#check @ReviewedHeckeEndpoint
#check TauCeti.permCoxeterSystem_simple
#check TauCeti.permCoxeterSystem_length_eq_card_inversion
#check Equiv.Perm.mul_apply
#check TauCeti.TypeAHeckeAlgebra.lift
#check TauCeti.TypeAHeckeAlgebra.hom_ext
#check TauCeti.TypeAHeckeAlgebra.coe_basisTw
#check TauCeti.TypeAHeckeAlgebra.Tw_wordProd
#print axioms TauCeti.TypeAHeckeAlgebra.lift
#print axioms TauCeti.TypeAHeckeAlgebra.coe_basisTw
#print axioms TauCeti.TypeAHeckeAlgebra.Tw_wordProd
#print axioms TauCeti.permCoxeterSystem_length_eq_card_inversion
