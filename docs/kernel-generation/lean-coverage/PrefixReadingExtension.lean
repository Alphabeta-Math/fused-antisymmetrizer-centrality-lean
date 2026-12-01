import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.Combinatorics.Young.StandardTableau.Order
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Fin.Basic

namespace OptionalTableauExtension

open TauCeti

noncomputable section

private def tail (μ lam : YoungDiagram) : Finset (ℕ × ℕ) := lam.cells \ μ.cells

private def prefixCellsEquiv {μ lam : YoungDiagram} (h : μ ≤ lam) :
    {c : ↥lam.cells // c.val ∈ μ} ≃ ↥μ.cells where
  toFun c := ⟨c.val.val, c.property⟩
  invFun c := ⟨⟨c.val, h c.property⟩, c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def tailCellsEquiv (μ lam : YoungDiagram) :
    {c : ↥lam.cells // ¬ c.val ∈ μ} ≃ ↥(tail μ lam) where
  toFun c := ⟨c.val.val, Finset.mem_sdiff.mpr ⟨c.val.property, c.property⟩⟩
  invFun c := ⟨⟨c.val, (Finset.mem_sdiff.mp c.property).1⟩,
    (Finset.mem_sdiff.mp c.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def tailIndices (μ lam : YoungDiagram) : Finset ℕ :=
  (tail μ lam).image (YoungDiagram.readingIndex lam)

private def tailReadingEquiv (μ lam : YoungDiagram) :
    ↥(tail μ lam) ≃ ↥(tailIndices μ lam) :=
  Equiv.ofBijective
    (fun c => ⟨YoungDiagram.readingIndex lam c.val,
      Finset.mem_image.mpr ⟨c.val, c.property, rfl⟩⟩)
    ⟨by
      intro c d hcd
      apply Subtype.ext
      exact YoungDiagram.eq_of_readingIndex_eq
        (Finset.mem_sdiff.mp c.property).1 (Finset.mem_sdiff.mp d.property).1
        (congrArg Subtype.val hcd), by
      intro j
      obtain ⟨c, hc, hj⟩ := Finset.mem_image.mp j.property
      exact ⟨⟨c, hc⟩, Subtype.ext hj⟩⟩

private theorem tailIndices_card (μ lam : YoungDiagram) :
    (tailIndices μ lam).card = (tail μ lam).card := by
  simpa using (Fintype.card_congr (tailReadingEquiv μ lam)).symm

private def tailRank (μ lam : YoungDiagram) : ↥(tail μ lam) ≃ Fin (tail μ lam).card :=
  (tailReadingEquiv μ lam).trans
    ((tailIndices μ lam).orderIsoOfFin (tailIndices_card μ lam)).symm.toEquiv

private theorem tailRank_lt {μ lam : YoungDiagram} (c d : ↥(tail μ lam))
    (h : YoungDiagram.readingIndex lam c.val < YoungDiagram.readingIndex lam d.val) :
    tailRank μ lam c < tailRank μ lam d :=
  ((tailIndices μ lam).orderIsoOfFin (tailIndices_card μ lam)).symm.strictMono h

private theorem card_split {μ lam : YoungDiagram} (h : μ ≤ lam) :
    μ.card + (tail μ lam).card = lam.card := by
  have hc := Finset.card_sdiff_add_card_eq_card (show μ.cells ⊆ lam.cells from h)
  change μ.cells.card + (lam.cells \ μ.cells).card = lam.cells.card
  omega

private def joinedTableau {μ lam : YoungDiagram} (h : μ ≤ lam)
    (S : StandardYoungTableau μ) : YoungTableau lam :=
  ((Equiv.sumCompl (fun c : ↥lam.cells => c.val ∈ μ)).symm.trans
    (Equiv.sumCongr (prefixCellsEquiv h) (tailCellsEquiv μ lam))).trans
      (((Equiv.sumCongr S.toTableau (tailRank μ lam)).trans finSumFinEquiv).trans
        (finCongr (card_split h)))

private theorem joined_prefix {μ lam : YoungDiagram} (h : μ ≤ lam)
    (S : StandardYoungTableau μ) (c : ↥lam.cells) (hc : c.val ∈ μ) :
    (joinedTableau h S c).val = (S ⟨c.val, hc⟩).val := by
  simp only [joinedTableau, Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos (p := fun c : ↥lam.cells => c.val ∈ μ) hc]
  rfl

private theorem joined_tail {μ lam : YoungDiagram} (h : μ ≤ lam)
    (S : StandardYoungTableau μ) (c : ↥lam.cells) (hc : ¬ c.val ∈ μ) :
    (joinedTableau h S c).val = μ.card +
      (tailRank μ lam ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩).val := by
  simp only [joinedTableau, Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_neg (p := fun c : ↥lam.cells => c.val ∈ μ) hc]
  rfl

private theorem reading_lt {lam : YoungDiagram} {c d : ↥lam.cells}
    (h₁ : c.val.1 ≤ d.val.1) (h₂ : c.val.2 ≤ d.val.2) (hne : c.val ≠ d.val) :
    YoungDiagram.readingIndex lam c.val < YoungDiagram.readingIndex lam d.val := by
  by_cases hf : c.val.1 < d.val.1
  · exact YoungDiagram.readingIndex_lt_readingIndex_of_fst_lt c.property hf
  · have he : c.val.1 = d.val.1 := by omega
    have hs : c.val.2 < d.val.2 := by
      by_contra! hn
      exact hne (Prod.ext he (by omega))
    exact YoungDiagram.readingIndex_lt_readingIndex_of_snd_lt he hs

private theorem joined_strict {μ lam : YoungDiagram} (h : μ ≤ lam)
    (S : StandardYoungTableau μ) (c d : ↥lam.cells)
    (h₁ : c.val.1 ≤ d.val.1) (h₂ : c.val.2 ≤ d.val.2) (hne : c.val ≠ d.val) :
    joinedTableau h S c < joinedTableau h S d := by
  apply Fin.lt_def.mpr
  by_cases hc : c.val ∈ μ
  · rw [joined_prefix h S c hc]
    by_cases hd : d.val ∈ μ
    · rw [joined_prefix h S d hd]
      exact S.apply_lt_apply_of_le h₁ h₂ (fun he => hne (congrArg (fun z : ↥μ.cells => z.val) he))
    · rw [joined_tail h S d hd]
      have hb := (S ⟨c.val, hc⟩).isLt
      omega
  · have hd : ¬ d.val ∈ μ := by
      intro hd
      exact hc (μ.up_left_mem h₁ h₂ hd)
    rw [joined_tail h S c hc, joined_tail h S d hd]
    apply Nat.add_lt_add_left
    exact tailRank_lt _ _ (reading_lt h₁ h₂ hne)

/-- Extend an arbitrary standard prefix; the complementary cells carry the
remaining labels in row-reading order. -/
def extendPrefixReading {μ lam : YoungDiagram} (h : μ ≤ lam)
    (S : StandardYoungTableau μ) : StandardYoungTableau lam where
  toTableau := joinedTableau h S
  row_strict' {i j₁ j₂} hj hc := by
    apply joined_strict h S
      ⟨(i, j₁), lam.up_left_mem le_rfl hj.le hc⟩ ⟨(i, j₂), hc⟩ le_rfl hj.le
    intro he
    exact hj.ne (congrArg Prod.snd he)
  col_strict' {i₁ i₂ j} hi hc := by
    apply joined_strict h S
      ⟨(i₁, j), lam.up_left_mem hi.le le_rfl hc⟩ ⟨(i₂, j), hc⟩ hi.le le_rfl
    intro he
    exact hi.ne (congrArg Prod.fst he)

@[simp]
theorem extendPrefixReading_prefix {μ lam : YoungDiagram} (h : μ ≤ lam)
    (S : StandardYoungTableau μ) (c : ↥μ.cells) :
    (extendPrefixReading h S ⟨c.val, h c.property⟩).val = (S c).val :=
  joined_prefix h S _ c.property

theorem extendPrefixReading_tail_ge {μ lam : YoungDiagram} (h : μ ≤ lam)
    (S : StandardYoungTableau μ) (c : ↥lam.cells) (hc : ¬ c.val ∈ μ) :
    μ.card ≤ (extendPrefixReading h S c).val := by
  change μ.card ≤ (joinedTableau h S c).val
  rw [joined_tail h S c hc]
  omega

theorem extendPrefixReading_tail_strict {μ lam : YoungDiagram} (h : μ ≤ lam)
    (S : StandardYoungTableau μ) (c d : ↥lam.cells)
    (hc : ¬ c.val ∈ μ) (hd : ¬ d.val ∈ μ)
    (hr : YoungDiagram.readingIndex lam c.val < YoungDiagram.readingIndex lam d.val) :
    extendPrefixReading h S c < extendPrefixReading h S d := by
  apply Fin.lt_def.mpr
  change (joinedTableau h S c).val < (joinedTableau h S d).val
  rw [joined_tail h S c hc, joined_tail h S d hd]
  apply Nat.add_lt_add_left
  exact tailRank_lt _ _ hr

end
end OptionalTableauExtension

#print axioms OptionalTableauExtension.extendPrefixReading
#print axioms OptionalTableauExtension.extendPrefixReading_prefix
#print axioms OptionalTableauExtension.extendPrefixReading_tail_ge
#print axioms OptionalTableauExtension.extendPrefixReading_tail_strict
