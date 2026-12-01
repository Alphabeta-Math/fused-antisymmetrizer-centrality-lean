import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.HeckeStandardBasisMultiplication
import FusedCentrality.ParabolicHeckeSubalgebra

set_option maxHeartbeats 2000000

theorem ParabolicAntisymmetrizer : (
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
  classical
  intro R _ q N r _hr k _hk m qInteger QP _hQP H cs samePart I J HJ T signWeight a
  -- Manuscript §1, Eq. (4): Tau Ceti implements the two-term pairing on
  -- standard-basis coefficients. The ascent and descent rules are the two
  -- cases of Alphabeta Math's reduced-word multiplication proof, steps 2.1
  -- and 3.1 (lem-hh-reduced-word-independence-and-length-multiplication).
  -- The two actions here use those compiled pairing lemmas, with the
  -- scalar quadratic verified separately for the sign weight.
  have hquad : signWeight * signWeight =
      ((q : R) - (↑(q⁻¹) : R)) * signWeight + 1 := by
    change (-(↑(q⁻¹) : R)) * (-(↑(q⁻¹) : R)) =
      ((q : R) - (↑(q⁻¹) : R)) * (-(↑(q⁻¹) : R)) + 1
    calc
      _ = ((q : R) - (↑(q⁻¹) : R)) * (-(↑(q⁻¹) : R)) +
          (q : R) * (↑(q⁻¹) : R) := by ring
      _ = _ := by rw [Units.mul_inv]
  have hsign : ∀ i ∈ I, T i * a = signWeight • a ∧ a * T i = signWeight • a := by
    intro i hi
    exact ⟨TauCeti.TypeAHeckeAlgebra.T_mul_parabolicEigenSum cs I hquad hi,
      TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_mul_T cs I hquad hi⟩
  have firstBlock (i : Fin (m - 1)) : i ∈ I ↔ (i : Nat) + 1 < r := Iff.rfl
  have sameBlock (i : Fin (m - 1)) :
      i ∈ J ↔ ((i : Nat) < r ↔ (i : Nat) + 1 < r) := Iff.rfl
  have hIJ : I ⊆ J := by
    intro i hi
    have h := (firstBlock i).mp hi
    exact (sameBlock i).mpr ⟨fun _ => h, fun _ => by omega⟩
  have ha : a ∈ HJ :=
    TauCeti.TypeAHeckeAlgebra.parabolic_mono (q := q) hIJ
      (TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_mem_parabolic (q := q) cs I signWeight)
  refine ⟨hsign, ha, ?_⟩
  have hgen (j : Fin (m - 1)) (hj : j ∈ J) : Commute a (T j) := by
    by_cases hjI : j ∈ I
    · exact (hsign j hjI).2.trans (hsign j hjI).1.symm
    -- Inside J, a generator outside I starts at or beyond the cut.
    -- The inequalities apply even when the second block has no generators.
    have hjr : r ≤ (j : Nat) := by
      apply Nat.le_of_not_gt
      intro hjlt
      exact hjI ((firstBlock j).mpr (((sameBlock j).mp hj).mp hjlt))
    have hdistant (i : Fin (m - 1)) (hi : i ∈ I) : Commute (T i) (T j) := by
      have hir := (firstBlock i).mp hi
      have hdistance : (i : Nat) + 2 ≤ (j : Nat) := by omega
      exact TauCeti.TypeAHeckeAlgebra.commute_T (q := q) (Or.inl hdistance)
    -- Step 1.1 of the same Alphabeta Math proof identifies a basis vector
    -- with the product on any reduced expression. Use the native reduced-word
    -- and distant-commutation lemmas that supply the corresponding clauses of
    -- HeckeStandardBasisMultiplication. The parabolic word supplier ensures
    -- every letter is in I.
    have hbasis (w : cs.parabolic I) :
        Commute (TauCeti.TypeAHeckeAlgebra.Tw q cs w) (T j) := by
      obtain ⟨word, hred, hletters, hw⟩ :=
        cs.exists_isReduced_wordProd_eq_of_mem_parabolic w.property
      rw [← hw, TauCeti.TypeAHeckeAlgebra.Tw_wordProd cs hred]
      apply Commute.list_prod_left
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hdistant i (hletters i hi)
    let := Fintype.ofFinite (cs.parabolic I)
    change Commute (TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I signWeight) (T j)
    rw [TauCeti.TypeAHeckeAlgebra.parabolicEigenSum_eq_sum]
    change _ * T j = T j * _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [smul_mul_assoc, mul_smul_comm, (hbasis w).eq]
  -- The type-A parabolic is definitionally the algebra adjoined from its
  -- generators. Use that native interface for this specialization of the
  -- scheduled universal parabolic-subalgebra predecessor.
  have hcentral (x : H) (hx : x ∈ Algebra.adjoin R (T '' J)) : Commute a x := by
    induction hx using Algebra.adjoin_induction with
    | mem _ hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact hgen j hj
    | algebraMap scalar => exact (Algebra.commutes scalar a).symm
    | add _ _ _ _ hx hy => exact hx.add_right hy
    | mul _ _ _ _ hx hy => exact hx.mul_right hy
  exact fun b => hcentral b b.property)
