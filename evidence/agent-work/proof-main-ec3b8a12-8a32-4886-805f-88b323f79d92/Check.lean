import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.TypeACoxeterPresentationAndLength

set_option maxHeartbeats 2000000

theorem HeckeStandardBasisMultiplication : (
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
) :=
(by
  intro R _ q N r _ k _ m qInteger QP _ H cs s T Tw c length
  -- Manuscript §1, Eq. (1): the native type-A presentation already imposes
  -- the quadratic, braid and distant-commutation relations. It works for
  -- every commutative R and unit q. The block hypotheses are only needed
  -- for later compression results.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨TauCeti.TypeAHeckeAlgebra.T_sub_algebraMap_mul_T_add_algebraMap_eq_zero i, ?_⟩
    simpa only [pow_two, add_comm] using TauCeti.TypeAHeckeAlgebra.T_mul_self (q := q) i
  · intro i j hij
    exact TauCeti.TypeAHeckeAlgebra.T_braid hij
  · intro i j hij
    exact (TauCeti.TypeAHeckeAlgebra.commute_T hij).eq
  · intro A _ _ f hquadratic hbraid hdistant
    -- Alphabeta Math, standard-basis proof step 1.1 uses the presentation
    -- for endomorphisms. Here the lift applies to any target R-algebra.
    -- https://alphabetamath.cc/item/thm-hh-generic-coxeter-hecke-standard-basis
    -- Its ordered braid and distance premises are exactly hbraid and
    -- hdistant, and the quadratic premise agrees after expanding the square.
    have hself (i : Fin (m - 1)) : f i * f i = c • f i + 1 := by
      simpa only [pow_two, add_comm] using hquadratic i
    let F : H →ₐ[R] A := TauCeti.TypeAHeckeAlgebra.lift (q := q) f hself
      (fun {i j} hij => hbraid i j hij) (fun {i j} hij => hdistant i j hij)
    have hF (i : Fin (m - 1)) : F (T i) = f i :=
      TauCeti.TypeAHeckeAlgebra.lift_T _ _ _ _ i
    refine ⟨F, hF, ?_⟩
    intro G hG
    exact TauCeti.TypeAHeckeAlgebra.hom_ext (fun i => (hG i).trans (hF i).symm)
  · -- Alphabeta Math step 3.1 combines spanning with independence by
    -- evaluating the regular action at the identity basis vector. The
    -- checked native basis packages that argument for type A directly over R.
    -- Portal steps 4.1 and 4.2 concern faithfulness and generic base change.
    -- The manuscript here asks for the basis over the given coefficient ring.
    exact ⟨TauCeti.TypeAHeckeAlgebra.basisTw q cs, fun w =>
      congrFun (TauCeti.TypeAHeckeAlgebra.coe_basisTw (q := q) cs) w⟩
  · intro word hword
    -- Step 2.1 of the standard-basis proof uses the product along a reduced
    -- expression. The native reduced-word lift supplies this identity by
    -- Matsumoto's theorem, as in step 1.1 of the reduced-word proof.
    -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
    exact TauCeti.TypeAHeckeAlgebra.Tw_wordProd (q := q) cs hword
  · intro i w
    -- The reduced-word proof uses prepending or appending in step 2.1
    -- and the quadratic relation in step 3.1. The native rules package
    -- these arguments using descent predicates. For manuscript Eq. (2),
    -- convert inversion counts to Coxeter lengths and then to those
    -- predicates, and match the summand order in the decreasing cases.
    have length_eq (v : Equiv.Perm (Fin m)) : cs.length v = length v :=
      TauCeti.permCoxeterSystem_length_eq_card_inversion v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact TauCeti.TypeAHeckeAlgebra.T_mul_Tw_of_not_isLeftDescent cs
        ((cs.not_isLeftDescent_iff).2 (by simpa only [length_eq] using h))
    · intro h
      have hd : cs.IsLeftDescent w i :=
        (cs.isLeftDescent_iff).2 (by simpa only [length_eq] using h)
      simpa only [add_comm] using TauCeti.TypeAHeckeAlgebra.T_mul_Tw_of_isLeftDescent cs hd
    · intro h
      exact TauCeti.TypeAHeckeAlgebra.Tw_mul_T_of_not_isRightDescent cs
        ((cs.not_isRightDescent_iff).2 (by simpa only [length_eq] using h))
    · intro h
      have hd : cs.IsRightDescent w i :=
        (cs.isRightDescent_iff).2 (by simpa only [length_eq] using h)
      simpa only [add_comm] using TauCeti.TypeAHeckeAlgebra.Tw_mul_T_of_isRightDescent cs hd)

#print axioms HeckeStandardBasisMultiplication
