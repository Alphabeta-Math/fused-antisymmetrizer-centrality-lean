import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
Local support for FullKernelGeneration, the horizontal edge in Theorem 1.2.
The normalized projector uses the reduced-word evaluation from Alphabeta Math,
lem-hh-reduced-word-independence-and-length-multiplication, step 1.1.
-/

namespace FullKernelHorizontalTail

open TauCeti TauCeti.TypeAHeckeAlgebra
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K]

abbrev Regular (q : Kˣ) :=
  ∀ d : ℕ, 0 < d → additiveContent ((q : K) ^ 2) (d : ℤ) ≠ 0

abbrev Interlaces (μ lam : YoungDiagram) :=
  ∀ r : ℕ, lam.rowLen (r + 1) ≤ μ.rowLen r ∧ μ.rowLen r ≤ lam.rowLen r

abbrev Cell (lam : YoungDiagram) := ↥lam.cells

def FitsPrefix (μ : YoungDiagram) {lam : YoungDiagram} (U : StandardYoungTableau lam) : Prop :=
  ∀ c : Cell lam, c.val ∈ μ ↔ (U c).val < μ.card

def CrossRow (μ : YoungDiagram) {lam : YoungDiagram} (p : Cell lam × Cell lam) : Prop :=
  p.1.val ∉ μ ∧ p.2.val ∉ μ ∧ p.1.val.1 < p.2.val.1

def crossRows (μ lam : YoungDiagram) : Finset (Cell lam × Cell lam) := by
  classical
  exact Finset.univ.filter (CrossRow μ)

theorem mem_crossRows {μ lam : YoungDiagram} {p : Cell lam × Cell lam} :
    p ∈ crossRows μ lam ↔ CrossRow μ p := by
  classical
  simp [crossRows]

def separation {lam : YoungDiagram} (p : Cell lam × Cell lam) : ℤ :=
  YoungDiagram.cellContent p.1.val - YoungDiagram.cellContent p.2.val

def factor (Q : K) {lam : YoungDiagram} (p : Cell lam × Cell lam) : K :=
  additiveContent Q (separation p + 1) / additiveContent Q (separation p)

def weight (Q : K) (μ : YoungDiagram) {lam : YoungDiagram} (U : StandardYoungTableau lam) : K :=
  ∏ p ∈ crossRows μ lam, if U p.2 < U p.1 then factor Q p else 1

theorem upper_right {μ lam : YoungDiagram} (h : Interlaces μ lam)
    {p : Cell lam × Cell lam} (hp : CrossRow μ p) : p.2.val.2 < p.1.val.2 := by
  have hb : p.2.val.2 < lam.rowLen p.2.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp p.2.property
  have ht : μ.rowLen p.1.val.1 ≤ p.1.val.2 :=
    Nat.le_of_not_gt (fun hc => hp.1 (YoungDiagram.mem_iff_lt_rowLen.mpr hc))
  exact hb.trans_le ((lam.rowLen_anti _ _ hp.2.2).trans ((h _).1.trans ht))

theorem separation_gt_one {μ lam : YoungDiagram} (h : Interlaces μ lam)
    {p : Cell lam × Cell lam} (hp : CrossRow μ p) : 1 < separation p := by
  have hc := upper_right h hp
  have hr := hp.2.2
  change 1 < ((p.1.val.2 : ℤ) - (p.1.val.1 : ℤ)) -
    ((p.2.val.2 : ℤ) - (p.2.val.1 : ℤ))
  omega

theorem content_ne_zero {q : Kˣ} (reg : Regular q) {d : ℤ} (hd : 0 < d) :
    additiveContent ((q : K) ^ 2) d ≠ 0 := by
  have h := reg d.toNat (by omega)
  rwa [Int.toNat_of_nonneg hd.le] at h

theorem weight_empty (Q : K) {μ : YoungDiagram} (U : StandardYoungTableau μ) :
    weight Q μ U = 1 := by
  have h : crossRows μ μ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (mem_crossRows.mp hp).1 p.1.property
  simp [weight, h]

theorem regular_of_sq_one [CharZero K] {q : Kˣ} (hq : (q : K) ^ 2 = 1) : Regular q := by
  intro d hd
  simpa [hq, additiveContent_one] using
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : K) ≠ 0)

theorem weight_ne_zero {q : Kˣ} (reg : Regular q) {μ lam : YoungDiagram}
    (h : Interlaces μ lam) (U : StandardYoungTableau lam) :
    weight ((q : K) ^ 2) μ U ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  split_ifs
  · have hd := separation_gt_one h (mem_crossRows.mp hp)
    exact div_ne_zero (content_ne_zero reg (by omega)) (content_ne_zero reg (by omega))
  · exact one_ne_zero

-- Comparisons of distinct labels are unchanged away from the two ordered
-- versions of the exchanged pair.
private theorem swap_lt_iff {m k : ℕ} (hk : k + 1 < m) {x y : Fin m}
    (hxy : x ≠ y)
    (h₁ : ¬ (x = ⟨k, by omega⟩ ∧ y = ⟨k + 1, hk⟩))
    (h₂ : ¬ (y = ⟨k, by omega⟩ ∧ x = ⟨k + 1, hk⟩)) :
    Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ x <
      Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ y ↔ x < y := by
  have hcov : (⟨k, by omega⟩ : Fin m) ⋖ ⟨k + 1, hk⟩ :=
    Fin.covBy_of_val_add_one_eq rfl
  refine ⟨fun hs => ?_, fun h => Equiv.swap_apply_lt_swap_apply hcov h h₁⟩
  by_contra hn
  exact (Equiv.swap_apply_lt_swap_apply hcov (lt_of_le_of_ne (le_of_not_gt hn) hxy.symm) h₂).not_gt hs

theorem weight_swap_upper_first (Q : K) {μ lam : YoungDiagram}
    (U : StandardYoungTableau lam) {k : ℕ} (hk : k + 1 < lam.card)
    (hs : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1)
    {p : Cell lam × Cell lam} (hp : CrossRow μ p)
    (ht : U p.1 = ⟨k, by omega⟩) (hb : U p.2 = ⟨k + 1, hk⟩) :
    weight Q μ (U.swap k hk hs) = factor Q p * weight Q μ U := by
  classical
  let V := U.swap k hk hs
  let s := crossRows μ lam
  let F (T : StandardYoungTableau lam) (z : Cell lam × Cell lam) :=
    if T z.2 < T z.1 then factor Q z else 1
  have hprod : (∏ z ∈ s.erase p, F V z) = ∏ z ∈ s.erase p, F U z := by
    apply Finset.prod_congr rfl
    intro z hz
    obtain ⟨hzne, hzmem⟩ := Finset.mem_erase.mp hz
    have hzrow := (mem_crossRows.mp hzmem).2.2
    have hzlabel : U z.2 ≠ U z.1 := by
      intro he
      have hc := congrArg (fun c : Cell lam => c.val.1) (U.injective he)
      exact hzrow.ne hc.symm
    have h₁ : ¬ (U z.2 = ⟨k, by omega⟩ ∧ U z.1 = ⟨k + 1, hk⟩) := by
      rintro ⟨h₂, h₁⟩
      have e₂ := congrArg (fun c : Cell lam => c.val.1) (U.injective (h₂.trans ht.symm))
      have e₁ := congrArg (fun c : Cell lam => c.val.1) (U.injective (h₁.trans hb.symm))
      have hprow := hp.2.2
      omega
    have h₂ : ¬ (U z.1 = ⟨k, by omega⟩ ∧ U z.2 = ⟨k + 1, hk⟩) := by
      rintro ⟨h₁, h₂⟩
      exact hzne (Prod.ext (U.injective (h₁.trans ht.symm)) (U.injective (h₂.trans hb.symm)))
    have hcmp : V z.2 < V z.1 ↔ U z.2 < U z.1 := by
      simp only [V, StandardYoungTableau.swap_apply]
      exact swap_lt_iff hk hzlabel h₁ h₂
    simp only [F, hcmp]
  have hlt : U p.1 < U p.2 := by rw [ht, hb]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  have hV : V p.2 < V p.1 := by
    simp only [V, StandardYoungTableau.swap_apply, ht, hb, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  have hmem : p ∈ s := mem_crossRows.mpr hp
  change (∏ z ∈ s, F V z) = factor Q p * (∏ z ∈ s, F U z)
  rw [← Finset.prod_erase_mul s (F V) hmem, ← Finset.prod_erase_mul s (F U) hmem, hprod]
  simp only [F, ite_eq_left hV, ite_eq_right hlt.not_gt, mul_one]
  exact mul_comm _ _

-- Scalar proof from FullKernelSupportAudit.horizontal_swap_ratios.
private theorem horizontal_swap_ratios {K : Type} [Field K] (Q : K) (hQ : Q ≠ 0)
    (D : ℤ) (hD : 1 < D) (h0 : additiveContent Q D ≠ 0)
    (h1 : additiveContent Q (D + 1) ≠ 0) :
    (seminormalDiag Q (-D) +
      seminormalOffDiag Q (-D) * (additiveContent Q (D + 1) / additiveContent Q D) = Q) ∧
    (seminormalDiag Q D +
      seminormalOffDiag Q D * (additiveContent Q D / additiveContent Q (D + 1)) = Q) := by
  have hrec : additiveContent Q (D + 1) = 1 + Q * additiveContent Q D := by
    rw [add_comm D, additiveContent_add hQ, additiveContent_one_right, zpow_one]
  have hprev : additiveContent Q D = additiveContent Q (D - 1) + Q ^ (D - 1) := by
    simpa only [sub_add_cancel] using additiveContent_add_one Q (D - 1)
  have hpow : Q ^ D = Q ^ (D - 1) * Q := by
    rw [← zpow_add_one₀ hQ, sub_add_cancel]
  constructor
  · rw [seminormalOffDiag_of_lt_neg_one (by omega), one_mul, seminormalDiag_neg hQ, hrec]
    field_simp [h0]
    ring
  · rw [seminormalOffDiag_of_one_lt hD, add_seminormalDiag_mul_seminormalDiag_neg h0,
      seminormalDiag_def]
    field_simp [h0, h1]
    rw [hpow]
    linear_combination -Q * hprev

private theorem weight_swap_lower_first {q : Kˣ} (reg : Regular q) {μ lam : YoungDiagram}
    (h : Interlaces μ lam) (U : StandardYoungTableau lam) {k : ℕ} (hk : k + 1 < lam.card)
    (hs : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1)
    {p : Cell lam × Cell lam} (hp : CrossRow μ p)
    (ht : U p.1 = ⟨k + 1, hk⟩) (hb : U p.2 = ⟨k, by omega⟩) :
    weight ((q : K) ^ 2) μ (U.swap k hk hs) =
      (additiveContent ((q : K) ^ 2) (separation p) /
        additiveContent ((q : K) ^ 2) (separation p + 1)) * weight ((q : K) ^ 2) μ U := by
  let V := U.swap k hk hs
  have hV : |YoungTableau.axialDistance V.toTableau k hk| ≠ 1 := by
    simpa only [V, StandardYoungTableau.toTableau_swap, YoungTableau.axialDistance_relabel_swap,
      abs_neg] using hs
  have he := weight_swap_upper_first ((q : K) ^ 2) V hk hV hp
    (by simp [V, ht]) (by simp [V, hb])
  have hback : V.swap k hk hV = U := StandardYoungTableau.swap_swap U k hk hs hV
  rw [hback] at he
  have hd := separation_gt_one h hp
  have h0 := content_ne_zero reg (show 0 < separation p by omega)
  have h1 := content_ne_zero reg (show 0 < separation p + 1 by omega)
  change weight ((q : K) ^ 2) μ V = _
  rw [he, factor, ← mul_assoc, div_mul_div_cancel₀ h1, div_self h0, one_mul]

private theorem diag_weight_of_rows {q : Kˣ} (reg : Regular q) {μ lam : YoungDiagram}
    (h : Interlaces μ lam) (U : StandardYoungTableau lam) {k : ℕ} (hk : k + 1 < lam.card)
    (hs : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1)
    {x y : Cell lam} (hx : U x = ⟨k, by omega⟩) (hy : U y = ⟨k + 1, hk⟩)
    (hxt : x.val ∉ μ) (hyt : y.val ∉ μ) (hrow : x.val.1 ≠ y.val.1) :
    let Q := (q : K) ^ 2
    let d := YoungTableau.axialDistance U.toTableau k hk
    seminormalDiag Q d * weight Q μ U +
        seminormalOffDiag Q d * weight Q μ (U.swap k hk hs) =
      Q * weight Q μ U := by
  dsimp only
  have hdist := YoungTableau.axialDistance_eq_of_apply_eq U.toTableau
    (show U.toTableau x = ⟨k, by omega⟩ from hx)
    (show U.toTableau y = ⟨k + 1, hk⟩ from hy)
  have hQ : (q : K) ^ 2 ≠ 0 := pow_ne_zero 2 (Units.ne_zero q)
  rcases lt_or_gt_of_ne hrow with hr | hr
  · let p : Cell lam × Cell lam := (x, y)
    have hp : CrossRow μ p := ⟨hxt, hyt, hr⟩
    have hd := separation_gt_one h hp
    have hscl := (horizontal_swap_ratios _ hQ _ hd (content_ne_zero reg (by omega))
      (content_ne_zero reg (by omega))).1
    have hdist' : YoungTableau.axialDistance U.toTableau k hk = -separation p := by
      rw [hdist, separation, neg_sub]
    rw [hdist', weight_swap_upper_first _ U hk hs hp hx hy, factor, ← mul_assoc,
      ← add_mul, hscl]
  · let p : Cell lam × Cell lam := (y, x)
    have hp : CrossRow μ p := ⟨hyt, hxt, hr⟩
    have hd := separation_gt_one h hp
    have hscl := (horizontal_swap_ratios _ hQ _ hd (content_ne_zero reg (by omega))
      (content_ne_zero reg (by omega))).2
    have hdist' : YoungTableau.axialDistance U.toTableau k hk = separation p := hdist
    rw [hdist', weight_swap_lower_first reg h U hk hs hp hy hx, ← mul_assoc,
      ← add_mul, hscl]

theorem mul_diag_weight {q : Kˣ} (reg : Regular q) {μ lam : YoungDiagram}
    (h : Interlaces μ lam) (U : StandardYoungTableau lam) (hU : FitsPrefix μ U)
    {k : ℕ} (hk : k + 1 < lam.card) (ha : μ.card ≤ k) :
    let Q := (q : K) ^ 2
    let d := YoungTableau.axialDistance U.toTableau k hk
    seminormalDiag Q d * weight Q μ U +
      (if hs : |d| = 1 then 0
       else seminormalOffDiag Q d * weight Q μ (U.swap k hk hs)) =
      Q * weight Q μ U := by
  dsimp only
  obtain ⟨x, hx⟩ := U.surjective (⟨k, by omega⟩ : Fin lam.card)
  obtain ⟨y, hy⟩ := U.surjective (⟨k + 1, hk⟩ : Fin lam.card)
  have hxt : x.val ∉ μ := by
    rw [hU x, hx]
    exact Nat.not_lt_of_ge ha
  have hyt : y.val ∉ μ := by
    rw [hU y, hy]
    exact Nat.not_lt_of_ge (ha.trans (Nat.le_succ k))
  by_cases hr : x.val.1 = y.val.1
  · have hd : YoungTableau.axialDistance U.toTableau k hk = 1 := by
      apply (U.axialDistance_eq_one_iff k hk).mpr
      rw [← hx, ← hy, ← StandardYoungTableau.toTableau_apply,
        ← StandardYoungTableau.toTableau_apply, YoungTableau.rowIndex_apply,
        YoungTableau.rowIndex_apply]
      exact hr.symm
    have hs : |YoungTableau.axialDistance U.toTableau k hk| = 1 := by simp [hd]
    rw [dite_eq_left hs, hd, seminormalDiag_one, add_zero]
  · have hs : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1 := by
      intro he
      rw [abs_eq zero_le_one] at he
      rcases he with he | he
      · have he := (U.axialDistance_eq_one_iff k hk).mp he
        rw [← hx, ← hy, ← StandardYoungTableau.toTableau_apply,
          ← StandardYoungTableau.toTableau_apply, YoungTableau.rowIndex_apply,
          YoungTableau.rowIndex_apply] at he
        exact hr he.symm
      · have he := (U.axialDistance_eq_neg_one_iff k hk).mp he
        rw [← hx, ← hy, ← StandardYoungTableau.toTableau_apply,
          ← StandardYoungTableau.toTableau_apply, YoungTableau.colIndex_apply,
          YoungTableau.colIndex_apply] at he
        rcases lt_or_gt_of_ne hr with hr | hr
        · exact (upper_right h (p := (x,y)) ⟨hxt, hyt, hr⟩).ne he
        · exact (upper_right h (p := (y,x)) ⟨hyt, hxt, hr⟩).ne he.symm
    rw [dite_eq_right hs]
    exact diag_weight_of_rows reg h U hk hs hx hy hxt hyt hr

#print axioms weight_swap_upper_first
#print axioms weight_ne_zero
#print axioms weight_empty
#print axioms regular_of_sq_one
#print axioms mul_diag_weight

end
end FullKernelHorizontalTail
