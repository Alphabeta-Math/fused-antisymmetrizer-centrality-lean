import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ParabolicAntisymmetrizer

set_option maxHeartbeats 2000000

namespace FirstColumnRestriction
open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.YoungTableau
open CoxeterSystem
variable {K : Type} [Field K] (q : Kˣ)

private abbrev Regular := ∀ d : Nat, 0 < d → additiveContent ((q : K)^2) (d : Int) ≠ 0

private abbrev prefixSet (n r : Nat) : Set (Fin (n - 1)) := {i | (i : Nat) + 1 < r}

private abbrev sign : K := -(↑q⁻¹ : K)

private noncomputable abbrev rep (reg : Regular q) (μ : YoungDiagram) :=
  seminormalRep q μ (fun d hd _ => reg d hd)

private noncomputable abbrev weighted (n r : Nat) :=
  parabolicEigenSum (q := q) (permCoxeterSystem n) (prefixSet n r) (sign q)

private noncomputable abbrev normalizer (r : Nat) : K :=
  ∑ w : Equiv.Perm (Fin r), (↑q⁻¹ : K) ^ (2 * (permCoxeterSystem r).length w)

private def columnPrefix {μ : YoungDiagram} (r : Nat) (U : StandardYoungTableau μ) : Prop :=
  ∀ i : Fin μ.card, (i : Nat) < r →
    rowIndex U.toTableau i = i.val ∧ colIndex U.toTableau i = 0

-- Lemma 7.3, first paragraph. Use the diagonal additive Murphy operators to identify
-- the sign coordinates directly. Their recursion works also at the printed q² = 1
-- specializations of CP (16), so one-box branching does not need iteration.
-- This also avoids the erroneous assertion in CP v1 Prop. 6.1, p. 25 that
-- adjacent column boxes are consecutively labeled in an arbitrary standard
-- tableau. In shape (2,1), labels 1,2 in the top row and 3 below give
-- column labels 1,3. Here the coordinate restrictions follow from the
-- Murphy recursion before the consecutive-column scalar case is used.
private theorem sign_murphy (reg : Regular q) {μ : YoungDiagram} {r : Nat}
    {v : StandardYoungTableau μ → K}
    (hv : ∀ i ∈ prefixSet μ.card r, rep q reg μ (T q i) v = sign q • v)
    (i : Fin μ.card) (hi : (i : Nat) < r) :
    rep q reg μ (additiveJucysMurphy q i) v =
      additiveContent ((q : K)^2) (-(i.val : Int)) • v := by
  obtain ⟨k, hk⟩ := i
  change k < r at hi
  induction k with
  | zero =>
    have : NeZero μ.card := ⟨by omega⟩
    rw [show (⟨0, hk⟩ : Fin μ.card) = 0 from Fin.ext rfl, additiveJucysMurphy_zero]
    simp
  | succ k ih =>
    have he := hv ⟨k, by omega⟩ (show k + 1 < r by omega)
    have ih' := ih (by omega) (by omega)
    rw [additiveJucysMurphy_succ]
    simp only [map_add, map_mul, map_smul, LinearMap.add_apply, mul_apply_eq_comp,
      LinearMap.smul_apply]
    rw [he, map_smul, ih', map_smul, map_smul, he]
    simp only [smul_smul, ← add_smul]
    congr 1
    change sign q * (additiveContent ((q : K)^2) (-(k : Int)) * sign q) +
      (↑q⁻¹ : K) * sign q = additiveContent ((q : K)^2) (-((k + 1 : Nat) : Int))
    rw [show -((k + 1 : Nat) : Int) = -1 + -(k : Int) by omega,
      additiveContent_add (pow_ne_zero _ q.ne_zero), zpow_neg_one]
    have hneg : additiveContent ((q : K)^2) (-1) = -((q : K)^2)⁻¹ := by
      simpa using additiveContent_neg_natCast ((q : K)^2) 1
    rw [hneg, ← inv_pow, ← Units.val_inv_eq_inv_val]
    simp only [sign]
    ring

private theorem row_le_label {μ : YoungDiagram} (U : StandardYoungTableau μ)
    {i j : Nat} (h : (i,j) ∈ μ) : i ≤ (U ⟨(i,j), h⟩).val := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h' := μ.up_left_mem (Nat.le_succ i) (le_refl j) h
    have hlt := U.col_strict (Nat.lt_succ_self i) h
    have hle := ih h'
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hle hlt)

private theorem sign_supported (reg : Regular q) {μ : YoungDiagram} {r : Nat}
    {v : StandardYoungTableau μ → K}
    (hv : ∀ i ∈ prefixSet μ.card r, rep q reg μ (T q i) v = sign q • v)
    (U : StandardYoungTableau μ) (hU : v U ≠ 0) : columnPrefix r U := by
  intro i hi
  have h := congrFun (sign_murphy q reg hv i hi) U
  rw [seminormalRep_additiveJucysMurphy_apply, Pi.smul_apply, smul_eq_mul] at h
  have he := mul_right_cancel₀ hU h
  have hQ : (q : K)^2 ≠ 0 := pow_ne_zero _ q.ne_zero
  have hc := (additiveContent_inj hQ (n := (|labelContent U.toTableau i - (-(i.val : Int))|).toNat + 1)
    (fun d hd _ => reg d hd) (by have := abs_nonneg (labelContent U.toTableau i - (-(i.val : Int))); omega)).mp he
  rw [labelContent_eq_colIndex_sub_rowIndex] at hc
  have hb := row_le_label U ((U.toTableau.symm i).property : (U.toTableau.symm i).val ∈ μ)
  change rowIndex U.toTableau i ≤ (U.toTableau (U.toTableau.symm i)).val at hb
  rw [Equiv.apply_symm_apply] at hb
  constructor <;> omega

private theorem column_basis_sign (reg : Regular q) {μ : YoungDiagram} {r : Nat}
    {U : StandardYoungTableau μ} (hU : columnPrefix r U)
    (i : Fin (μ.card - 1)) (hi : i ∈ prefixSet μ.card r) :
    rep q reg μ (T q i) (Pi.single U (1 : K)) = sign q • Pi.single U 1 := by
  classical
  have hi' := i.isLt
  change (i : Nat) + 1 < r at hi
  have h₀ := hU ⟨i.val, by omega⟩ (show i.val < r by omega)
  have h₁ := hU ⟨i.val + 1, by omega⟩ hi
  have hd : axialDistance U.toTableau i.val (by omega) = -1 := by
    rw [axialDistance_def, labelContent_eq_colIndex_sub_rowIndex, labelContent_eq_colIndex_sub_rowIndex, h₀.1, h₀.2, h₁.1, h₁.2]
    simp
  rw [seminormalRep_T_single_of_abs_eq_one i U (by rw [hd]; decide), hd,
    seminormalDiag_neg_one (pow_ne_zero _ q.ne_zero)]
  simp [sign]


private theorem normalizer_ne_zero (reg : Regular q) (r : Nat) :
    normalizer q r ≠ 0 := by
  classical
  change (∑ w : Equiv.Perm (Fin r), (↑q⁻¹ : K) ^ (2 * (permCoxeterSystem r).length w)) ≠ 0
  simp only [pow_mul, Units.val_inv_eq_inv_val]
  rw [sum_pow_permCoxeterSystem_length]
  refine Finset.prod_ne_zero_iff.mpr fun d hd hz => ?_
  have hQ : (q : K)^2 ≠ 0 := pow_ne_zero _ q.ne_zero
  have hnd : additiveContent ((q : K)^2) (-(d : Int)) ≠ 0 :=
    mt (additiveContent_neg_eq_zero_iff hQ (d : Int)).mp (reg d (by have := (Finset.mem_Icc.mp hd).1; omega))
  rw [inv_pow] at hz
  apply hnd
  rw [additiveContent_neg_natCast]
  simp_rw [show ∀ i : Nat, ((q : K)^2)⁻¹ ^ (i + 1) = ((q : K)^2)⁻¹ ^ i * ((q : K)^2)⁻¹ by intro i; rw [pow_succ]]
  rw [← Finset.sum_mul, hz, zero_mul, neg_zero]

private theorem prefix_weight_sum {n r : Nat} (hr : r ≤ n)
    [Fintype ((permCoxeterSystem n).parabolic (prefixSet n r))] :
    (∑ w : (permCoxeterSystem n).parabolic (prefixSet n r),
      sign q ^ (2 * (permCoxeterSystem n).length w)) = normalizer q r := by
  classical
  let f : Fin (r - 1) → Fin (n - 1) := Fin.castLE (by omega)
  have hf : ∀ i j, CoxeterMatrix.A (r - 1) i j = CoxeterMatrix.A (n - 1) (f i) (f j) := by
    intro i j
    simp only [coxeterMatrixA_apply, Fin.ext_iff, f, Fin.val_castLE]
  have hset : Set.range f = prefixSet n r := by
    ext i
    change (∃ j, f j = i) ↔ i.val + 1 < r
    constructor
    · rintro ⟨j, rfl⟩
      have := j.isLt
      change j.val + 1 < r
      omega
    · intro hi
      exact ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
  let g := (permCoxeterSystem r).parabolicHom (permCoxeterSystem n) hf
  have hg : g.range = (permCoxeterSystem n).parabolic (prefixSet n r) := by
    rw [← hset]
    exact (permCoxeterSystem r).range_parabolicHom hf
  let e : Equiv.Perm (Fin r) ≃ (permCoxeterSystem n).parabolic (prefixSet n r) :=
    Equiv.ofBijective (fun w => ⟨g w, hg ▸ ⟨w, rfl⟩⟩)
      ⟨fun _ _ h => (permCoxeterSystem r).parabolicHom_injective hf (congrArg Subtype.val h),
        fun w => by
          have hw : (w : Equiv.Perm (Fin n)) ∈ g.range := hg.symm ▸ w.property
          obtain ⟨x, hx⟩ := hw
          exact ⟨x, Subtype.ext hx⟩⟩
  symm
  refine Fintype.sum_equiv e _ _ fun w => ?_
  change (↑q⁻¹ : K) ^ (2 * (permCoxeterSystem r).length w) =
    sign q ^ (2 * (permCoxeterSystem n).length (g w))
  rw [(permCoxeterSystem r).length_parabolicHom hf w]
  simp only [sign, pow_mul, neg_sq]

-- Lemma 7.3 uses the sign projector. The reduced products used here are
-- Alphabeta Math reduced-word independence, step 1.1, and the left eigenrelation
-- is the specialization of its length multiplication, steps 2.1 and 3.1.
private theorem weighted_fixes (reg : Regular q) {μ : YoungDiagram} {r : Nat} (hr : r ≤ μ.card)
    {v : StandardYoungTableau μ → K}
    (hv : ∀ i ∈ prefixSet μ.card r, rep q reg μ (T q i) v = sign q • v) :
    rep q reg μ ((normalizer q r)⁻¹ • weighted q μ.card r) v = v := by
  classical
  let cs := permCoxeterSystem μ.card
  let I := prefixSet μ.card r
  let := Fintype.ofFinite (cs.parabolic I)
  have hprod (ω : List (Fin (μ.card - 1))) (hω : ∀ i ∈ ω, i ∈ I) :
      rep q reg μ ((ω.map (T q)).prod) v = sign q ^ ω.length • v := by
    induction ω with
    | nil => simp
    | cons i ω ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, mul_apply_eq_comp]
      rw [ih (fun j hj => hω j (List.mem_cons_of_mem _ hj)), map_smul,
        hv i (hω i (List.mem_cons_self ..)), smul_smul, pow_succ]
  have hb (w : cs.parabolic I) :
      rep q reg μ (Tw q cs w) v = sign q ^ cs.length w • v := by
    obtain ⟨ω, hred, hω, hw⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic w.property
    rw [← hw, TauCeti.TypeAHeckeAlgebra.Tw_wordProd cs hred, hprod ω hω, hred.eq]
  have hw : rep q reg μ (weighted q μ.card r) v = normalizer q r • v := by
    change rep q reg μ (parabolicEigenSum (q := q) cs I (sign q)) v = _
    rw [parabolicEigenSum_eq_sum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_smul,
      ← pow_add, ← two_mul, ← Finset.sum_smul]
    exact congrArg (· • v) (prefix_weight_sum q hr)
  rw [map_smul, LinearMap.smul_apply, hw, smul_smul, inv_mul_cancel₀ (normalizer_ne_zero q reg r),
    one_smul]

private abbrev PrefixLeft (n r : Nat) :=
  ∀ i ∈ prefixSet n r, T q i * weighted q n r = sign q • weighted q n r

-- The registered endpoint applies with the manuscript's original block
-- hypothesis. Its auxiliary quantum-factorial unit follows from regularity.
private theorem registered_prefix_left (reg : Regular q) {N n : Nat}
    (hN : 2 ≤ N) (k : Fin (N + 1) → Nat) (hk : ∀ i, 0 < k i)
    (hn : n = ∑ i, k i) : PrefixLeft q n (N + 1) := by
  subst n
  have hQP : IsUnit (∏ i : Fin (N + 1), ∏ j ∈ Finset.range (k i),
      ∑ a ∈ Finset.range (j + 1), ((q : K)^2)^a) := by
    apply isUnit_iff_ne_zero.mpr
    refine Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [← additiveContent_natCast]
    exact reg _ (Nat.succ_pos _)
  have h := (ParabolicAntisymmetrizer K q N (by omega) k hk hQP).1
  intro i hi
  exact (h i hi).1

private theorem range_is_sign (reg : Regular q) {μ : YoungDiagram} {r : Nat}
    (hleft : PrefixLeft q μ.card r)
    (v : StandardYoungTableau μ → K) (i : Fin (μ.card - 1)) (hi : i ∈ prefixSet μ.card r) :
      let w := rep q reg μ ((normalizer q r)⁻¹ • weighted q μ.card r) v
      rep q reg μ (T q i) w = sign q • w := by
  have hl := hleft i hi
  dsimp
  rw [← mul_apply_eq_comp, ← map_mul, mul_smul_comm, hl, smul_comm (normalizer q r)⁻¹,
    map_smul, LinearMap.smul_apply]

end FirstColumnRestriction
namespace FirstColumnRestriction
open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.YoungTableau
open Function.ExtendByZero

private def rightShift (c : Nat × Nat) : Nat × Nat := (c.1, c.2 + 1)

private theorem rightShift_injective : Function.Injective rightShift := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [rightShift] at h
  exact Prod.ext h.1 h.2

private noncomputable def deleteColumn (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.preimage rightShift rightShift_injective.injOn
  isLowerSet := by
    intro a b hab hb
    apply Finset.mem_preimage.mpr
    apply μ.isLowerSet _ (Finset.mem_preimage.mp hb)
    exact ⟨hab.1, Nat.succ_le_succ hab.2⟩

private theorem mem_deleteColumn {μ : YoungDiagram} {c : Nat × Nat} :
    c ∈ deleteColumn μ ↔ rightShift c ∈ μ :=
  Finset.mem_preimage (hf := rightShift_injective.injOn)

private theorem rowLen_deleteColumn (μ : YoungDiagram) (i : Nat) :
    (deleteColumn μ).rowLen i = μ.rowLen i - 1 := by
  have he (j : Nat) : j < (deleteColumn μ).rowLen i ↔ j + 1 < μ.rowLen i := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_deleteColumn]
    exact YoungDiagram.mem_iff_lt_rowLen
  have h := he ((deleteColumn μ).rowLen i)
  have h' := he (μ.rowLen i - 1)
  omega

private def shiftCell {μ : YoungDiagram} (c : ↥(deleteColumn μ).cells) : ↥μ.cells :=
  ⟨rightShift c.val, mem_deleteColumn.mp c.property⟩

private def firstCell {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r) (i : Fin r) : ↥μ.cells :=
  ⟨(i.val, 0), YoungDiagram.mem_iff_lt_colLen.mpr (h ▸ i.isLt : i.val < μ.colLen 0)⟩

private noncomputable def cellSplit {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r) :
    Fin r ⊕ ↥(deleteColumn μ).cells ≃ ↥μ.cells := by
  refine Equiv.ofBijective (Sum.elim (firstCell h) shiftCell) ⟨?_, ?_⟩
  · intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Fin.ext (congrArg (fun c : ↥μ.cells => c.val.1) hab))
      | inr b =>
        have he := congrArg (fun c : ↥μ.cells => c.val.2) hab
        change 0 = b.val.2 + 1 at he
        omega
    | inr a =>
      cases b with
      | inl b =>
        have he := congrArg (fun c : ↥μ.cells => c.val.2) hab
        change a.val.2 + 1 = 0 at he
        omega
      | inr b => exact congrArg Sum.inr (Subtype.ext (rightShift_injective (congrArg Subtype.val hab)))
  · rintro ⟨⟨i,j⟩, hc⟩
    cases j with
    | zero => exact ⟨Sum.inl ⟨i, h ▸ YoungDiagram.mem_iff_lt_colLen.mp hc⟩, rfl⟩
    | succ j => exact ⟨Sum.inr ⟨(i,j), mem_deleteColumn.mpr hc⟩, rfl⟩

private theorem card_split {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r) :
    r + (deleteColumn μ).card = μ.card := by
  simpa [YoungDiagram.card] using Fintype.card_congr (cellSplit h)

private noncomputable def attachLabel {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    (S : StandardYoungTableau (deleteColumn μ)) : YoungTableau μ :=
  (cellSplit h).symm.trans ((Equiv.sumCongr (Equiv.refl (Fin r)) S.toTableau).trans
    (finSumFinEquiv.trans (finCongr (card_split h))))

private theorem attachLabel_first {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    (S : StandardYoungTableau (deleteColumn μ)) (i : Fin r) :
    (attachLabel h S (firstCell h i)).val = i.val := by
  have he : cellSplit h (Sum.inl i) = firstCell h i := rfl
  rw [← he]
  simp [attachLabel, finSumFinEquiv_apply_left]

private theorem attachLabel_shift {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    (S : StandardYoungTableau (deleteColumn μ)) (c : ↥(deleteColumn μ).cells) :
    (attachLabel h S (shiftCell c)).val = r + (S c).val := by
  have he : cellSplit h (Sum.inr c) = shiftCell c := rfl
  rw [← he]
  simp [attachLabel, finSumFinEquiv_apply_right]

private noncomputable def attachColumn {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    (S : StandardYoungTableau (deleteColumn μ)) : StandardYoungTableau μ where
  toTableau := attachLabel h S
  row_strict' := by
    intro i j₁ j₂ hj hc
    cases j₂ with
    | zero => omega
    | succ j₂ =>
      have hc₂ : (i, j₂) ∈ deleteColumn μ := mem_deleteColumn.mpr hc
      change (attachLabel h S _).val < (attachLabel h S (shiftCell ⟨(i,j₂), hc₂⟩)).val
      rw [attachLabel_shift]
      cases j₁ with
      | zero =>
        have hi : i < r := h ▸ YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) hc)
        change (attachLabel h S (firstCell h ⟨i, hi⟩)).val < _
        rw [attachLabel_first]
        exact hi.trans_le (Nat.le_add_right _ _)
      | succ j₁ =>
        have hlt : j₁ < j₂ := by omega
        have hc₁ := (deleteColumn μ).up_left_mem le_rfl hlt.le hc₂
        change (attachLabel h S (shiftCell ⟨(i,j₁), hc₁⟩)).val < _
        rw [attachLabel_shift]
        exact Nat.add_lt_add_left (S.row_strict hlt hc₂) _
  col_strict' := by
    intro i₁ i₂ j hi hc
    cases j with
    | zero =>
      have hi₂ : i₂ < r := h ▸ YoungDiagram.mem_iff_lt_colLen.mp hc
      change (attachLabel h S (firstCell h ⟨i₁, hi.trans hi₂⟩)).val <
        (attachLabel h S (firstCell h ⟨i₂, hi₂⟩)).val
      rwa [attachLabel_first, attachLabel_first]
    | succ j =>
      have hc₂ : (i₂, j) ∈ deleteColumn μ := mem_deleteColumn.mpr hc
      have hc₁ := (deleteColumn μ).up_left_mem hi.le le_rfl hc₂
      change (attachLabel h S (shiftCell ⟨(i₁,j), hc₁⟩)).val <
        (attachLabel h S (shiftCell ⟨(i₂,j), hc₂⟩)).val
      rw [attachLabel_shift, attachLabel_shift]
      exact Nat.add_lt_add_left (S.col_strict hi hc₂) _

private theorem attachColumn_prefix {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    (S : StandardYoungTableau (deleteColumn μ)) : columnPrefix r (attachColumn h S) := by
  intro i hi
  let c := firstCell h ⟨i.val, hi⟩
  have he : (attachColumn h S).toTableau c = i := Fin.ext (attachLabel_first h S ⟨i.val, hi⟩)
  constructor
  · rw [← he, rowIndex_apply, show (c.val).1 = i.val from rfl]
    exact congrArg Fin.val he.symm
  · rw [← he, colIndex_apply]
    rfl

private theorem attachColumn_injective {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r) :
    Function.Injective (attachColumn h) := by
  intro S U he
  apply StandardYoungTableau.ext
  intro c
  have hc := congrArg (fun (T : StandardYoungTableau μ) => (T (shiftCell c)).val) he
  change (attachLabel h S (shiftCell c)).val = (attachLabel h U (shiftCell c)).val at hc
  rw [attachLabel_shift, attachLabel_shift] at hc
  exact Fin.ext (Nat.add_left_cancel hc)

private theorem prefix_first {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    {U : StandardYoungTableau μ} (hU : columnPrefix r U) (i : Fin r) :
    (U (firstCell h i)).val = i.val := by
  have hm := card_split h
  let j : Fin μ.card := ⟨i.val, by have := i.isLt; omega⟩
  have hj := hU j i.isLt
  have he : U.toTableau.symm j = firstCell h i := Subtype.ext (Prod.ext hj.1 hj.2)
  exact congrArg Fin.val (he ▸ U.toTableau.apply_symm_apply j)

private theorem prefix_tail_ge {μ : YoungDiagram} {r : Nat} {U : StandardYoungTableau μ}
    (hU : columnPrefix r U) (c : ↥(deleteColumn μ).cells) :
    r ≤ (U (shiftCell c)).val := by
  by_contra! hl
  have he := (hU (U (shiftCell c)) hl).2
  change colIndex U.toTableau (U.toTableau (shiftCell c)) = _ at he
  rw [colIndex_apply] at he
  exact Nat.succ_ne_zero _ he

private noncomputable def detachColumn {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    {U : StandardYoungTableau μ} (hU : columnPrefix r U) : StandardYoungTableau (deleteColumn μ) := by
  let v (c : ↥(deleteColumn μ).cells) : Fin (deleteColumn μ).card :=
    ⟨(U (shiftCell c)).val - r, by
      have hv := (U (shiftCell c)).isLt
      have hc := card_split h
      have hl := prefix_tail_ge hU c
      omega⟩
  have hinj : Function.Injective v := by
    intro a b hab
    have he := congrArg Fin.val hab
    change (U (shiftCell a)).val - r = (U (shiftCell b)).val - r at he
    apply Subtype.ext
    apply rightShift_injective
    change (shiftCell a).val = (shiftCell b).val
    apply congrArg Subtype.val
    apply U.injective
    apply Fin.ext
    have ha := prefix_tail_ge hU a
    have hb := prefix_tail_ge hU b
    omega
  refine ⟨Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [YoungDiagram.card]⟩), ?_, ?_⟩
  · intro i j₁ j₂ hj hc
    have hc₁ : (i,j₁) ∈ deleteColumn μ := (deleteColumn μ).up_left_mem le_rfl hj.le hc
    have hlt := U.row_strict (Nat.succ_lt_succ hj) (mem_deleteColumn.mp hc)
    change (U (shiftCell ⟨(i,j₁), hc₁⟩)).val < (U (shiftCell ⟨(i,j₂), hc⟩)).val at hlt
    change (U (shiftCell ⟨(i,j₁), hc₁⟩)).val - r < (U (shiftCell ⟨(i,j₂), hc⟩)).val - r
    have hl := prefix_tail_ge hU ⟨(i,j₁), (deleteColumn μ).up_left_mem le_rfl hj.le hc⟩
    omega
  · intro i₁ i₂ j hi hc
    have hc₁ : (i₁,j) ∈ deleteColumn μ := (deleteColumn μ).up_left_mem hi.le le_rfl hc
    have hlt := U.col_strict hi (mem_deleteColumn.mp hc)
    change (U (shiftCell ⟨(i₁,j), hc₁⟩)).val < (U (shiftCell ⟨(i₂,j), hc⟩)).val at hlt
    change (U (shiftCell ⟨(i₁,j), hc₁⟩)).val - r < (U (shiftCell ⟨(i₂,j), hc⟩)).val - r
    have hl := prefix_tail_ge hU ⟨(i₁,j), (deleteColumn μ).up_left_mem hi.le le_rfl hc⟩
    omega

private theorem attach_detach {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    {U : StandardYoungTableau μ} (hU : columnPrefix r U) :
    attachColumn h (detachColumn h hU) = U := by
  apply StandardYoungTableau.ext
  intro c
  obtain ⟨a, rfl⟩ := (cellSplit h).surjective c
  apply Fin.ext
  cases a with
  | inl i =>
    change (attachLabel h (detachColumn h hU) (firstCell h i)).val = (U (firstCell h i)).val
    rw [attachLabel_first, prefix_first h hU]
  | inr a =>
    change (attachLabel h (detachColumn h hU) (shiftCell a)).val = (U (shiftCell a)).val
    rw [attachLabel_shift]
    change r + ((U (shiftCell a)).val - r) = (U (shiftCell a)).val
    have := prefix_tail_ge hU a
    omega

private theorem mem_range_attachColumn {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    (U : StandardYoungTableau μ) : U ∈ Set.range (attachColumn h) ↔ columnPrefix r U :=
  ⟨by rintro ⟨S, rfl⟩; exact attachColumn_prefix h S, fun hU => ⟨detachColumn h hU, attach_detach h hU⟩⟩

end FirstColumnRestriction
namespace FirstColumnRestriction
open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.YoungTableau
open Function.ExtendByZero
variable {K : Type} [Field K] (q : Kˣ)

private theorem attached_content {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    (S : StandardYoungTableau (deleteColumn μ)) (i : Fin (deleteColumn μ).card) :
    labelContent (attachColumn h S).toTableau ⟨r + i.val, by
      have hcard := card_split h
      have hi := i.isLt
      omega⟩ = labelContent S.toTableau i + 1 := by
  let c := S.toTableau.symm i
  have hs : S.toTableau c = i := S.toTableau.apply_symm_apply i
  have hb : (attachColumn h S).toTableau (shiftCell c) =
      ⟨r + i.val, by have hcard := card_split h; have hi := i.isLt; omega⟩ := by
    apply Fin.ext
    change (attachLabel h S (shiftCell c)).val = r + i.val
    rw [attachLabel_shift, ← StandardYoungTableau.toTableau_apply, hs]
  rw [← hb, ← hs, labelContent_apply, labelContent_apply, YoungDiagram.cellContent_def,
    YoungDiagram.cellContent_def]
  change ((c.val.2 + 1 : Nat) : Int) - (c.val.1 : Int) =
    (c.val.2 : Int) - (c.val.1 : Int) + 1
  omega

private theorem attached_distance {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    (S : StandardYoungTableau (deleteColumn μ)) (j : Nat) (hj : j + 1 < (deleteColumn μ).card) :
    axialDistance (attachColumn h S).toTableau (r + j) (by have := card_split h; omega) =
      axialDistance S.toTableau j hj := by
  rw [axialDistance_def, axialDistance_def]
  change labelContent (attachColumn h S).toTableau ⟨r + (j + 1), _⟩ -
    labelContent (attachColumn h S).toTableau ⟨r + j, _⟩ = _
  rw [attached_content h S ⟨j + 1, hj⟩, attached_content h S ⟨j, by omega⟩]
  omega

private theorem attached_swap {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r)
    (S : StandardYoungTableau (deleteColumn μ)) (j : Nat) (hj : j + 1 < (deleteColumn μ).card)
    (hs : |axialDistance S.toTableau j hj| ≠ 1) :
    (attachColumn h S).swap (r + j) (by have := card_split h; omega)
      (by rwa [attached_distance h S j hj]) = attachColumn h (S.swap j hj hs) := by
  have hcard := card_split h
  apply StandardYoungTableau.ext
  intro c
  obtain ⟨a, rfl⟩ := (cellSplit h).surjective c
  apply Fin.ext
  rw [StandardYoungTableau.swap_apply]
  cases a with
  | inl i =>
    change (Equiv.swap (⟨r + j, _⟩ : Fin μ.card) ⟨r + j + 1, _⟩
      (attachLabel h S (firstCell h i))).val =
        (attachLabel h (S.swap j hj hs) (firstCell h i)).val
    rw [Equiv.swap_apply_of_ne_of_ne, attachLabel_first, attachLabel_first]
    · intro he
      have hval := congrArg Fin.val he
      rw [attachLabel_first] at hval
      change i.val = r + j at hval
      have := i.isLt
      omega
    · intro he
      have hval := congrArg Fin.val he
      rw [attachLabel_first] at hval
      change i.val = r + j + 1 at hval
      have := i.isLt
      omega
  | inr c =>
    change (Equiv.swap (⟨r + j, _⟩ : Fin μ.card) ⟨r + j + 1, _⟩
      (attachLabel h S (shiftCell c))).val =
        (attachLabel h (S.swap j hj hs) (shiftCell c)).val
    rw [attachLabel_shift, StandardYoungTableau.swap_apply]
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp only [attachLabel_shift] at * <;> omega

private noncomputable abbrev extendColumn {μ : YoungDiagram} {r : Nat} (h : μ.colLen 0 = r) :=
  linearMap K K (attachColumn h)

-- Lemma 7.3, second paragraph, using CP (15)–(16) through the compiled
-- seminormal formula. The common shift of the contents cancels for each tail generator.
private theorem tail_intertwines (reg : Regular q) {μ : YoungDiagram} {r : Nat}
    (h : μ.colLen 0 = r) (j : Fin ((deleteColumn μ).card - 1)) :
    let i : Fin (μ.card - 1) := ⟨r + j.val, by have hcard := card_split h; have hj := j.isLt; omega⟩
    (rep q reg μ (T q i)) ∘ₗ extendColumn (K := K) h =
      extendColumn (K := K) h ∘ₗ (rep q reg (deleteColumn μ) (T q j)) := by
  classical
  intro i
  apply (Pi.basisFun K (StandardYoungTableau (deleteColumn μ))).ext
  intro S
  rw [Pi.basisFun_apply]
  change (rep q reg μ (T q i)) (extendColumn (K := K) h (Pi.single S 1)) =
    extendColumn (K := K) h (rep q reg (deleteColumn μ) (T q j) (Pi.single S 1))
  rw [linearMap_single K (attachColumn_injective h)]
  have hdist : axialDistance (attachColumn h S).toTableau i.val (by have := i.isLt; omega) =
      axialDistance S.toTableau j.val (by have := j.isLt; omega) :=
    attached_distance h S j.val (by have := j.isLt; omega)
  by_cases hs : |axialDistance S.toTableau j.val (by have := j.isLt; omega)| = 1
  · rw [seminormalRep_T_single_of_abs_eq_one i _ (by rwa [hdist]),
      seminormalRep_T_single_of_abs_eq_one j _ hs, map_smul,
      linearMap_single K (attachColumn_injective h), hdist]
  · rw [seminormalRep_T_single_of_abs_ne_one i _ (by rwa [hdist]),
      seminormalRep_T_single_of_abs_ne_one j _ hs, map_add, map_smul, map_smul,
      linearMap_single K (attachColumn_injective h), linearMap_single K (attachColumn_injective h),
      attached_swap h S j.val (by have := j.isLt; omega) hs, hdist]

private theorem extend_is_sign (reg : Regular q) {μ : YoungDiagram} {r : Nat}
    (h : μ.colLen 0 = r) (i : Fin (μ.card - 1)) (hi : i ∈ prefixSet μ.card r)
    (v : StandardYoungTableau (deleteColumn μ) → K) :
    rep q reg μ (T q i) (extendColumn (K := K) h v) = sign q • extendColumn (K := K) h v := by
  classical
  have hf : (rep q reg μ (T q i)) ∘ₗ extendColumn (K := K) h =
      sign q • extendColumn (K := K) h := by
    apply (Pi.basisFun K (StandardYoungTableau (deleteColumn μ))).ext
    intro S
    rw [Pi.basisFun_apply]
    change rep q reg μ (T q i) (extendColumn (K := K) h (Pi.single S 1)) =
      sign q • extendColumn (K := K) h (Pi.single S 1)
    rw [linearMap_single K (attachColumn_injective h)]
    exact column_basis_sign q reg (attachColumn_prefix h S) i hi
  exact LinearMap.congr_fun hf v

private noncomputable abbrev signRange (reg : Regular q) (μ : YoungDiagram) (r : Nat) :=
  LinearMap.range (rep q reg μ ((normalizer q r)⁻¹ • weighted q μ.card r))

private theorem signRange_eq_bot (reg : Regular q) {μ : YoungDiagram} {r : Nat}
    (hleft : PrefixLeft q μ.card r) (hr : r ≤ μ.card) (h : μ.colLen 0 < r) : signRange q reg μ r = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro v ⟨u, rfl⟩
  rw [Submodule.mem_bot]
  funext S
  by_contra! hS
  have hh := sign_supported q reg (range_is_sign q reg hleft u) S hS
  let i : Fin μ.card := ⟨μ.colLen 0, by omega⟩
  have hi := hh i h
  have hc := rowIndex_lt_colLen_zero S.toTableau i
  rw [hi.1] at hc
  exact Nat.lt_irrefl _ hc

private theorem extend_range (reg : Regular q) {μ : YoungDiagram} {r : Nat}
    (hleft : PrefixLeft q μ.card r) (h : μ.colLen 0 = r) : LinearMap.range (extendColumn (K := K) h) = signRange q reg μ r := by
  apply le_antisymm
  · rintro v ⟨u, rfl⟩
    have hr := card_split h
    exact ⟨extendColumn (K := K) h u, weighted_fixes q reg (by omega) (extend_is_sign q reg h · · u)⟩
  · rintro v ⟨u, rfl⟩
    let v := rep q reg μ ((normalizer q r)⁻¹ • weighted q μ.card r) u
    refine ⟨fun S => v (attachColumn h S), ?_⟩
    change extendColumn (K := K) h (fun S => v (attachColumn h S)) = v
    funext T
    by_cases hT : T ∈ Set.range (attachColumn h)
    · obtain ⟨S, rfl⟩ := hT
      exact linearMap_apply_of_injective K (attachColumn_injective h) _ _
    · rw [linearMap_apply_of_notMem_range K _ hT]
      by_contra! hv
      exact hT ((mem_range_attachColumn h T).mpr (sign_supported q reg (range_is_sign q reg hleft u) T (Ne.symm hv)))

private noncomputable def signEquiv (reg : Regular q) {μ : YoungDiagram} {r : Nat}
    (hleft : PrefixLeft q μ.card r) (h : μ.colLen 0 = r) : (StandardYoungTableau (deleteColumn μ) → K) ≃ₗ[K] signRange q reg μ r :=
  (LinearEquiv.ofInjective (extendColumn (K := K) h) (by
    intro u v he
    funext S
    have he' := congrFun he (attachColumn h S)
    rwa [linearMap_apply_of_injective K (attachColumn_injective h),
      linearMap_apply_of_injective K (attachColumn_injective h)] at he')).trans
    (LinearEquiv.ofEq _ _ (extend_range q reg hleft h))

private theorem signEquiv_apply (reg : Regular q) {μ : YoungDiagram} {r : Nat}
    (hleft : PrefixLeft q μ.card r) (h : μ.colLen 0 = r) (v : StandardYoungTableau (deleteColumn μ) → K) :
    (signEquiv q reg hleft h v : StandardYoungTableau μ → K) = extendColumn (K := K) h v := rfl

end FirstColumnRestriction
namespace FirstColumnRestriction
open TauCeti TauCeti.TypeAHeckeAlgebra
variable {K : Type} [Field K]

private theorem firstColumn (q : Kˣ) (regular : Regular q) :
  ∀ (N : Nat) (_ : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      ∀ (shape : YoungDiagram) (hsize : shape.card = m),
        let V := TauCeti.StandardYoungTableau shape → K
        let ρ := TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
          (fun d hd _ => regular d hd)
        let prefixIndices : Set (Fin (shape.card - 1)) :=
          {i | Fin.val i + 1 < r}
        let signScalar : K := -((q⁻¹ : Units K) : K)
        let a := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q)
          (TauCeti.permCoxeterSystem shape.card) prefixIndices signScalar
        let p := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
          (fun w => ((q⁻¹ : Units K) : K) ^ (2 * (TauCeti.permCoxeterSystem r).length w))
        let signPart : Submodule K V := LinearMap.range (ρ (p⁻¹ • a))
        (shape.colLen 0 < r → signPart = ⊥) ∧
        (shape.colLen 0 = r →
          ∃ (ν : YoungDiagram) (hν : ν.card = m - r),
            (∀ row : Nat, ν.rowLen row = shape.rowLen row - 1) ∧
            let U := TauCeti.StandardYoungTableau ν → K
            let σ := TauCeti.TypeAHeckeAlgebra.seminormalRep q ν
              (fun d hd _ => regular d hd)
            ∃ f : U ≃ₗ[K] signPart,
              let includeSign : U → V := fun u => (f u : V)
              (∀ (i : Fin (shape.card - 1)) (_ : i ∈ prefixIndices) (u : U),
                ρ (TauCeti.TypeAHeckeAlgebra.T q i) (includeSign u) =
                  signScalar • includeSign u) ∧
              (∀ (j : Fin (ν.card - 1)) (u : U),
                ρ (TauCeti.TypeAHeckeAlgebra.T q
                  (⟨r + Fin.val j, by
                    have hj := j.isLt
                    omega⟩ : Fin (shape.card - 1))) (includeSign u) =
                  includeSign (σ (TauCeti.TypeAHeckeAlgebra.T q j) u))) := by
  classical
  intro N hN r k hk m μ hsize V ρ I aSign a p signPart
  have hrm : r ≤ m := by
    change r ≤ ∑ i, k i
    calc
      r = ∑ _ : Fin r, (1 : Nat) := by simp
      _ ≤ ∑ i, k i := Finset.sum_le_sum fun i _ => hk i
  have hr : r ≤ μ.card := hsize ▸ hrm
  have hleft := registered_prefix_left q regular hN k hk hsize
  constructor
  · intro h
    exact signRange_eq_bot q regular hleft hr h
  · intro h
    refine ⟨deleteColumn μ, ?_, rowLen_deleteColumn μ, signEquiv q regular hleft h, ?_, ?_⟩
    · have := card_split h
      omega
    · intro i hi u
      change rep q regular μ (T q i) (signEquiv q regular hleft h u : V) =
        sign q • (signEquiv q regular hleft h u : V)
      rw [signEquiv_apply]
      exact extend_is_sign q regular h i hi u
    · intro j u
      change rep q regular μ (T q (⟨r + j.val, _⟩ : Fin (μ.card - 1)))
        (signEquiv q regular hleft h u : V) =
        (signEquiv q regular hleft h (rep q regular (deleteColumn μ) (T q j) u) : V)
      rw [signEquiv_apply, signEquiv_apply]
      exact LinearMap.congr_fun (tail_intertwines q regular h j) u

end FirstColumnRestriction

theorem FirstColumnSignRestriction : (
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      ∀ (shape : YoungDiagram) (hsize : shape.card = m),
        let V := TauCeti.StandardYoungTableau shape → K
        let ρ := TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
          (fun d hd _ => regular d hd)
        let prefixIndices : Set (Fin (shape.card - 1)) :=
          {i | Fin.val i + 1 < r}
        let signScalar : K := -((q⁻¹ : Units K) : K)
        let a := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q)
          (TauCeti.permCoxeterSystem shape.card) prefixIndices signScalar
        let p := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
          (fun w => ((q⁻¹ : Units K) : K) ^ (2 * (TauCeti.permCoxeterSystem r).length w))
        let signPart : Submodule K V := LinearMap.range (ρ (p⁻¹ • a))
        (shape.colLen 0 < r → signPart = ⊥) ∧
        (shape.colLen 0 = r →
          ∃ (ν : YoungDiagram) (hν : ν.card = m - r),
            (∀ row : Nat, ν.rowLen row = shape.rowLen row - 1) ∧
            let U := TauCeti.StandardYoungTableau ν → K
            let σ := TauCeti.TypeAHeckeAlgebra.seminormalRep q ν
              (fun d hd _ => regular d hd)
            ∃ f : U ≃ₗ[K] signPart,
              let includeSign : U → V := fun u => (f u : V)
              (∀ (i : Fin (shape.card - 1)) (_ : i ∈ prefixIndices) (u : U),
                ρ (TauCeti.TypeAHeckeAlgebra.T q i) (includeSign u) =
                  signScalar • includeSign u) ∧
              (∀ (j : Fin (ν.card - 1)) (u : U),
                ρ (TauCeti.TypeAHeckeAlgebra.T q
                  (⟨r + Fin.val j, by
                    have hj := j.isLt
                    omega⟩ : Fin (shape.card - 1))) (includeSign u) =
                  includeSign (σ (TauCeti.TypeAHeckeAlgebra.T q j) u)))
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 q.ne_zero) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
) :=
(by
  let finish (K : Type) [Field K] (q : Units K) (reg : FirstColumnRestriction.Regular q) :=
    @FirstColumnRestriction.firstColumn K _ q reg
  exact ⟨fun q hq => finish Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 q.ne_zero) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm)),
    finish (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
      intro d hd hz
      have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
        have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
          (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
        change TauCeti.TypeAHeckeAlgebra.additiveContent
          ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
        rw [hz, mul_zero, zpow_natCast] at hmul
        exact sub_eq_zero.mp hmul.symm
      rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
        ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
      have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
        ((RatFunc.algebraMap_injective Complex) hpow)
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
      omega)⟩)
