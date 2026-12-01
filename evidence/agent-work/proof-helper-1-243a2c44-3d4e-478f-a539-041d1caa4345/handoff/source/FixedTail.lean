import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import Mathlib.Data.Finset.Sort

namespace FullKernelProof.FixedTail
open TauCeti TauCeti.TypeAHeckeAlgebra

variable {μ ν : YoungDiagram}

abbrev SkewCell (μ ν : YoungDiagram) := ↥(ν.cells \ μ.cells)

def innerCell (h : μ ≤ ν) (c : ↥μ.cells) : ↥ν.cells := ⟨c.val, h c.property⟩
def outerCell (c : SkewCell μ ν) : ↥ν.cells :=
  ⟨c.val, (Finset.mem_sdiff.mp c.property).1⟩

structure Tail (μ ν : YoungDiagram) (b : ℕ) where
  label : SkewCell μ ν ≃ Fin b
  row_lt : ∀ (c d : SkewCell μ ν), c.val.1 = d.val.1 → c.val.2 < d.val.2 → label c < label d
  col_lt : ∀ (c d : SkewCell μ ν), c.val.1 < d.val.1 → c.val.2 = d.val.2 → label c < label d

@[ext] theorem Tail.ext {b : ℕ} {S T : Tail μ ν b} (h : ∀ c, S.label c = T.label c) :
    S = T := by
  cases S
  cases T
  congr
  exact Equiv.ext h

def HasShape (μ : YoungDiagram) (U : StandardYoungTableau ν) : Prop :=
  ∀ c : ↥ν.cells, c.val ∈ μ ↔ (U c).val < μ.card

private theorem row_lt {δ : YoungDiagram} (U : StandardYoungTableau δ) (c d : ↥δ.cells)
    (hrow : c.val.1 = d.val.1) (hlt : c.val.2 < d.val.2) : U c < U d := by
  obtain ⟨⟨i, j⟩, hc⟩ := c
  obtain ⟨⟨i', j'⟩, hd⟩ := d
  dsimp at hrow hlt
  subst i'
  exact U.row_strict hlt hd

private theorem col_lt {δ : YoungDiagram} (U : StandardYoungTableau δ) (c d : ↥δ.cells)
    (hlt : c.val.1 < d.val.1) (hcol : c.val.2 = d.val.2) : U c < U d := by
  obtain ⟨⟨i, j⟩, hc⟩ := c
  obtain ⟨⟨i', j'⟩, hd⟩ := d
  dsimp at hlt hcol
  subst j'
  exact U.col_strict hlt hd

section
variable {K : Type} [Field K] (q : Kˣ)
  (reg : ∀ d : ℕ, 0 < d → additiveContent ((q : K) ^ 2) d ≠ 0)

private noncomputable abbrev action {a : ℕ} {δ : YoungDiagram} (hc : a = δ.card) :
    TypeAHeckeAlgebra K q a →ₐ[K] Module.End K (StandardYoungTableau δ → K) :=
  (seminormalRep q δ (fun d hd _ => reg d hd)).comp
    (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) hc).toAlgHom

private theorem action_T {a : ℕ} {δ : YoungDiagram} (hc : a = δ.card) (i : Fin (a - 1)) :
    action q reg hc (T q i) =
      seminormalRep q δ (fun d hd _ => reg d hd) (T q ⟨i.val, by omega⟩) := by
  subst a
  rfl

end

variable (h : μ ≤ ν) {b : ℕ} (hs : μ.card + b = ν.card)

private def glueLabel (P : StandardYoungTableau μ) (S : Tail μ ν b) (c : ↥ν.cells) :
    Fin ν.card := by
  classical
  exact if hc : c.val ∈ μ then
    ⟨(P ⟨c.val, hc⟩).val, by have := (P ⟨c.val, hc⟩).isLt; omega⟩
  else
    ⟨μ.card + (S.label ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩).val, by
      have := (S.label ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩).isLt
      omega⟩

private theorem glueLabel_inner (P : StandardYoungTableau μ) (S : Tail μ ν b)
    (c : ↥μ.cells) : (glueLabel hs P S (innerCell h c)).val = (P c).val := by
  classical
  simp [glueLabel, innerCell]

private theorem glueLabel_outer (P : StandardYoungTableau μ) (S : Tail μ ν b)
    (c : SkewCell μ ν) :
    (glueLabel hs P S (outerCell c)).val = μ.card + (S.label c).val := by
  classical
  change (glueLabel hs P S ⟨c.val, (Finset.mem_sdiff.mp c.property).1⟩).val = _
  unfold glueLabel
  have hn : c.val ∉ μ := (Finset.mem_sdiff.mp c.property).2
  rw [dite_eq_right hn]

include h in
private theorem glueLabel_bijective (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    Function.Bijective (glueLabel hs P S) := by
  classical
  constructor
  · intro c d he
    have hv := congrArg Fin.val he
    by_cases hc : c.val ∈ μ <;> by_cases hd : d.val ∈ μ
    · simp only [glueLabel, dite_eq_left hc, dite_eq_left hd] at hv
      exact Subtype.ext (congrArg (fun z : ↥μ.cells => z.val) (P.injective (Fin.ext hv)))
    · simp only [glueLabel, dite_eq_left hc, dite_eq_right hd] at hv
      have := (P ⟨c.val, hc⟩).isLt
      omega
    · simp only [glueLabel, dite_eq_right hc, dite_eq_left hd] at hv
      have := (P ⟨d.val, hd⟩).isLt
      omega
    · simp only [glueLabel, dite_eq_right hc, dite_eq_right hd, Nat.add_left_cancel_iff] at hv
      exact Subtype.ext (congrArg (fun z : SkewCell μ ν => z.val) (S.label.injective (Fin.ext hv)))
  · intro k
    by_cases hk : k.val < μ.card
    · obtain ⟨c, hc⟩ := P.surjective ⟨k.val, hk⟩
      exact ⟨innerCell h c, Fin.ext ((glueLabel_inner h hs P S c).trans (congrArg Fin.val hc))⟩
    · let j : Fin b := ⟨k.val - μ.card, by have := k.isLt; omega⟩
      obtain ⟨c, hc⟩ := S.label.surjective j
      refine ⟨outerCell c, Fin.ext ((glueLabel_outer hs P S c).trans ?_)⟩
      have e : (S.label c).val = k.val - μ.card := congrArg Fin.val hc
      omega

private theorem glueLabel_lt (P : StandardYoungTableau μ) (S : Tail μ ν b)
    (c d : ↥ν.cells) (hdown : d.val ∈ μ → c.val ∈ μ)
    (hP : ∀ hc hd, P ⟨c.val, hc⟩ < P ⟨d.val, hd⟩)
    (hS : ∀ hc hd, S.label ⟨c.val, hc⟩ < S.label ⟨d.val, hd⟩) :
    glueLabel hs P S c < glueLabel hs P S d := by
  classical
  by_cases hd : d.val ∈ μ
  · simp only [glueLabel, dite_eq_left hd, dite_eq_left (hdown hd), Fin.lt_def]
    exact hP (hdown hd) hd
  · by_cases hc : c.val ∈ μ
    · simp only [glueLabel, dite_eq_left hc, dite_eq_right hd, Fin.lt_def]
      have := (P ⟨c.val, hc⟩).isLt
      omega
    · simp only [glueLabel, dite_eq_right hc, dite_eq_right hd, Fin.lt_def, Nat.add_lt_add_iff_left]
      exact hS _ _

noncomputable def glue (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    StandardYoungTableau ν where
  toTableau := Equiv.ofBijective (glueLabel hs P S) (glueLabel_bijective h hs P S)
  row_strict' hlt hd := by
    apply glueLabel_lt hs
    · exact μ.up_left_mem le_rfl hlt.le
    · intro ha hb
      exact row_lt P ⟨_, ha⟩ ⟨_, hb⟩ rfl hlt
    · intro ha hb
      exact S.row_lt ⟨_, ha⟩ ⟨_, hb⟩ rfl hlt
  col_strict' hlt hd := by
    apply glueLabel_lt hs
    · exact μ.up_left_mem hlt.le le_rfl
    · intro ha hb
      exact col_lt P ⟨_, ha⟩ ⟨_, hb⟩ hlt rfl
    · intro ha hb
      exact S.col_lt ⟨_, ha⟩ ⟨_, hb⟩ hlt rfl

theorem glue_inner (P : StandardYoungTableau μ) (S : Tail μ ν b) (c : ↥μ.cells) :
    (glue h hs P S (innerCell h c)).val = (P c).val := glueLabel_inner h hs P S c

theorem glue_outer (P : StandardYoungTableau μ) (S : Tail μ ν b) (c : SkewCell μ ν) :
    (glue h hs P S (outerCell c)).val = μ.card + (S.label c).val :=
  glueLabel_outer hs P S c

theorem glue_hasShape (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    HasShape μ (glue h hs P S) := by
  classical
  intro c
  change _ ↔ (glueLabel hs P S c).val < _
  by_cases hc : c.val ∈ μ
  · simp only [hc, true_iff, glueLabel]
    exact (P ⟨c.val, hc⟩).isLt
  · simp [hc, glueLabel]


private theorem tail_ge {U : StandardYoungTableau ν} (hu : HasShape μ U)
    (c : SkewCell μ ν) : μ.card ≤ (U (outerCell c)).val :=
  Nat.le_of_not_lt (fun hl => (Finset.mem_sdiff.mp c.property).2 ((hu _).2 hl))

private def prefixLabel (U : StandardYoungTableau ν) (hu : HasShape μ U) (c : ↥μ.cells) :
    Fin μ.card := ⟨(U (innerCell h c)).val, (hu _).1 c.property⟩

include hs in
noncomputable def extractPrefix (U : StandardYoungTableau ν) (hu : HasShape μ U) :
    StandardYoungTableau μ where
  toTableau := Equiv.ofBijective (prefixLabel h U hu) (by
    constructor
    · intro c d he
      have e : innerCell h c = innerCell h d := U.injective (Fin.ext (congrArg (fun k : Fin μ.card => k.val) he))
      exact Subtype.ext (congrArg (fun z : ↥ν.cells => z.val) e)
    · intro k
      have hk : k.val < ν.card := k.isLt.trans_le (by rw [← hs]; omega)
      obtain ⟨c, hc⟩ := U.surjective ⟨k.val, hk⟩
      have hv : (U c).val = k.val := congrArg Fin.val hc
      exact ⟨⟨c.val, (hu c).2 (hv ▸ k.isLt)⟩, Fin.ext hv⟩)
  row_strict' hlt hd := row_lt U _ _ rfl hlt
  col_strict' hlt hd := col_lt U _ _ hlt rfl

theorem prefix_val (U : StandardYoungTableau ν) (hu : HasShape μ U) (c : ↥μ.cells) :
    (extractPrefix h hs U hu c).val = (U (innerCell h c)).val := rfl

include hs in
private def tailLabel (U : StandardYoungTableau ν) (hu : HasShape μ U)
    (c : SkewCell μ ν) : Fin b :=
  ⟨(U (outerCell c)).val - μ.card, by have := (U (outerCell c)).isLt; have := tail_ge hu c; omega⟩

noncomputable def tail (U : StandardYoungTableau ν) (hu : HasShape μ U) : Tail μ ν b where
  label := Equiv.ofBijective (tailLabel hs U hu) (by
    constructor
    · intro c d he
      have hv := congrArg Fin.val he
      change (U (outerCell c)).val - μ.card = (U (outerCell d)).val - μ.card at hv
      have hc := tail_ge hu c
      have hd := tail_ge hu d
      have e : outerCell c = outerCell d := U.injective (Fin.ext (by omega))
      exact Subtype.ext (congrArg (fun z : ↥ν.cells => z.val) e)
    · intro j
      have hj : μ.card + j.val < ν.card := by have := j.isLt; omega
      obtain ⟨c, hc⟩ := U.surjective ⟨μ.card + j.val, hj⟩
      have hv : (U c).val = μ.card + j.val := congrArg Fin.val hc
      have hn : c.val ∉ μ := fun hm => by have := (hu c).1 hm; omega
      refine ⟨⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hn⟩⟩, Fin.ext ?_⟩
      change (U c).val - μ.card = j.val
      omega)
  row_lt c d hr hj := by
    have hl := Fin.lt_def.mp (row_lt U (outerCell c) (outerCell d) hr hj)
    have hc := tail_ge hu c
    change (U (outerCell c)).val - μ.card < (U (outerCell d)).val - μ.card
    omega
  col_lt c d hi hc := by
    have hl := Fin.lt_def.mp (col_lt U (outerCell c) (outerCell d) hi hc)
    have ha := tail_ge hu c
    change (U (outerCell c)).val - μ.card < (U (outerCell d)).val - μ.card
    omega

theorem tail_val (U : StandardYoungTableau ν) (hu : HasShape μ U) (c : SkewCell μ ν) :
    ((tail hs U hu).label c).val = (U (outerCell c)).val - μ.card := rfl

theorem prefix_glue (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    extractPrefix h hs (glue h hs P S) (glue_hasShape h hs P S) = P := by
  apply StandardYoungTableau.ext
  intro c
  apply Fin.ext
  exact glue_inner h hs P S c

theorem tail_glue (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    tail hs (glue h hs P S) (glue_hasShape h hs P S) = S := by
  apply Tail.ext
  intro c
  apply Fin.ext
  rw [tail_val, glue_outer, Nat.add_sub_cancel_left]

theorem glue_prefix_tail (U : StandardYoungTableau ν) (hu : HasShape μ U) :
    glue h hs (extractPrefix h hs U hu) (tail hs U hu) = U := by
  classical
  apply StandardYoungTableau.ext
  intro c
  apply Fin.ext
  by_cases hc : c.val ∈ μ
  · change (glue h hs _ _ (innerCell h ⟨c.val, hc⟩)).val = _
    rw [glue_inner, prefix_val]
    rfl
  · let d : SkewCell μ ν := ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩
    change (glue h hs _ _ (outerCell d)).val = (U (outerCell d)).val
    rw [glue_outer, tail_val, Nat.add_sub_of_le (tail_ge hu d)]

noncomputable def coordinates :
    StandardYoungTableau μ × Tail μ ν b ≃ {U : StandardYoungTableau ν // HasShape μ U} where
  toFun x := ⟨glue h hs x.1 x.2, glue_hasShape h hs x.1 x.2⟩
  invFun U := (extractPrefix h hs U.val U.property, tail hs U.val U.property)
  left_inv x := Prod.ext (prefix_glue h hs x.1 x.2) (tail_glue h hs x.1 x.2)
  right_inv U := Subtype.ext (glue_prefix_tail h hs U.val U.property)


private def swapLabel (k x : ℕ) : ℕ := if x = k then k + 1 else if x = k + 1 then k else x

private theorem swap_val (U : StandardYoungTableau ν) {k : ℕ} {hk : k + 1 < ν.card}
    (hn : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1) (c : ↥ν.cells) :
    (U.swap k hk hn c).val = swapLabel k (U c).val := by
  rw [StandardYoungTableau.swap_apply, Equiv.swap_apply_def]
  simp only [swapLabel, ← Fin.val_inj]
  split_ifs <;> rfl

private theorem swapLabel_of_lt {a k x : ℕ} (hk : k + 1 < a) (hx : a ≤ x) :
    swapLabel k x = x := by unfold swapLabel; split_ifs <;> omega

private theorem swapLabel_of_ge {a k x : ℕ} (hk : a ≤ k) (hx : x < a) :
    swapLabel k x = x := by unfold swapLabel; split_ifs <;> omega

private theorem swapLabel_lt_iff {a k x : ℕ} (hk : k + 1 < a ∨ a ≤ k) :
    swapLabel k x < a ↔ x < a := by unfold swapLabel; split_ifs <;> omega

private theorem swapLabel_add (a i j : ℕ) :
    swapLabel (a + i) (a + j) = a + swapLabel i j := by
  unfold swapLabel
  split_ifs <;> omega

theorem swap_hasShape_iff (U : StandardYoungTableau ν) {k : ℕ} {hk : k + 1 < ν.card}
    (hn : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1) (hc : k + 1 < μ.card ∨ μ.card ≤ k) :
    HasShape μ (U.swap k hk hn) ↔ HasShape μ U := by
  unfold HasShape
  simp only [swap_val U hn, swapLabel_lt_iff hc]

private theorem distance_of_labels {δ : YoungDiagram} (U : StandardYoungTableau δ) {k : ℕ}
    {hk : k + 1 < δ.card} (c d : ↥δ.cells) (hc : (U c).val = k)
    (hd : (U d).val = k + 1) :
    YoungTableau.axialDistance U.toTableau k hk =
      YoungDiagram.cellContent d.val - YoungDiagram.cellContent c.val :=
  YoungTableau.axialDistance_eq_of_apply_eq U.toTableau (Fin.ext hc) (Fin.ext hd)

theorem glue_prefix_distance (P : StandardYoungTableau μ) (S : Tail μ ν b) {i : ℕ}
    (hi : i + 1 < μ.card) :
    YoungTableau.axialDistance (glue h hs P S).toTableau i (by omega) =
      YoungTableau.axialDistance P.toTableau i hi := by
  obtain ⟨c, hc⟩ := P.surjective ⟨i, by omega⟩
  obtain ⟨d, hd⟩ := P.surjective ⟨i + 1, hi⟩
  have hc' : (P c).val = i := congrArg Fin.val hc
  have hd' : (P d).val = i + 1 := congrArg Fin.val hd
  rw [distance_of_labels _ c d hc' hd']
  exact distance_of_labels _ (innerCell h c) (innerCell h d)
    ((glue_inner h hs P S c).trans hc') ((glue_inner h hs P S d).trans hd')

theorem glue_prefix_swap (P : StandardYoungTableau μ) (S : Tail μ ν b) {i : ℕ}
    (hi : i + 1 < μ.card) (hn : |YoungTableau.axialDistance P.toTableau i hi| ≠ 1) :
    (glue h hs P S).swap i (by omega) (by rwa [glue_prefix_distance h hs P S hi]) =
      glue h hs (P.swap i hi hn) S := by
  classical
  apply StandardYoungTableau.ext
  intro c
  apply Fin.ext
  by_cases hc : c.val ∈ μ
  · change ((glue h hs P S).swap i _ _ (innerCell h ⟨c.val, hc⟩)).val =
      (glue h hs (P.swap i hi hn) S (innerCell h ⟨c.val, hc⟩)).val
    rw [swap_val, glue_inner, glue_inner, swap_val]
  · let d : SkewCell μ ν := ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩
    change ((glue h hs P S).swap i _ _ (outerCell d)).val =
      (glue h hs (P.swap i hi hn) S (outerCell d)).val
    rw [swap_val, glue_outer, glue_outer, swapLabel_of_lt hi (Nat.le_add_right ..)]

def tailDistance (S : Tail μ ν b) (j : ℕ) (hj : j + 1 < b) : ℤ :=
  YoungDiagram.cellContent (S.label.symm ⟨j + 1, hj⟩).val -
    YoungDiagram.cellContent (S.label.symm ⟨j, by omega⟩).val

theorem glue_tail_distance (P : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) :
    YoungTableau.axialDistance (glue h hs P S).toTableau (μ.card + j) (by omega) =
      tailDistance S j hj := by
  let c := S.label.symm ⟨j, by omega⟩
  let d := S.label.symm ⟨j + 1, hj⟩
  have hc : (S.label c).val = j := congrArg Fin.val (S.label.apply_symm_apply _)
  have hd : (S.label d).val = j + 1 := congrArg Fin.val (S.label.apply_symm_apply _)
  apply distance_of_labels _ (outerCell c) (outerCell d)
  · rw [glue_outer, hc]
  · rw [glue_outer, hd, Nat.add_assoc]

noncomputable def tailSwap (P : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) (hn : |tailDistance S j hj| ≠ 1) : Tail μ ν b :=
  have hk : μ.card + j + 1 < ν.card := by omega
  have hn' : |YoungTableau.axialDistance (glue h hs P S).toTableau (μ.card + j) hk| ≠ 1 := by
    rwa [glue_tail_distance h hs P S hj]
  tail hs ((glue h hs P S).swap (μ.card + j) hk hn')
    ((swap_hasShape_iff _ hn' (.inr (Nat.le_add_right ..))).2 (glue_hasShape h hs P S))

private theorem tailSwap_val (P : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) (hn : |tailDistance S j hj| ≠ 1) (c : SkewCell μ ν) :
    ((tailSwap h hs P S hj hn).label c).val = swapLabel j (S.label c).val := by
  unfold tailSwap
  rw [tail_val, swap_val, glue_outer, swapLabel_add, Nat.add_sub_cancel_left]

theorem tailSwap_independent (P P' : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) (hn : |tailDistance S j hj| ≠ 1) :
    tailSwap h hs P S hj hn = tailSwap h hs P' S hj hn := by
  apply Tail.ext
  intro c
  apply Fin.ext
  rw [tailSwap_val, tailSwap_val]

theorem glue_tail_swap (P P' : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) (hn : |tailDistance S j hj| ≠ 1) :
    (glue h hs P S).swap (μ.card + j) (by omega) (by rwa [glue_tail_distance h hs P S hj]) =
      glue h hs P (tailSwap h hs P' S hj hn) := by
  classical
  apply StandardYoungTableau.ext
  intro c
  apply Fin.ext
  by_cases hc : c.val ∈ μ
  · change ((glue h hs P S).swap (μ.card + j) _ _ (innerCell h ⟨c.val, hc⟩)).val =
      (glue h hs P _ (innerCell h ⟨c.val, hc⟩)).val
    rw [swap_val, glue_inner, glue_inner, swapLabel_of_ge (Nat.le_add_right ..) (Fin.isLt _)]
  · let d : SkewCell μ ν := ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩
    change ((glue h hs P S).swap (μ.card + j) _ _ (outerCell d)).val =
      (glue h hs P _ (outerCell d)).val
    rw [swap_val, glue_outer, glue_outer, swapLabel_add, tailSwap_val]


section Action

variable {K : Type} [Field K] (q : Kˣ)
  (reg : ∀ d : ℕ, 0 < d → additiveContent ((q : K) ^ 2) d ≠ 0)

noncomputable def weighted (w : Tail μ ν b → K) :
    (StandardYoungTableau μ → K) →ₗ[K] (StandardYoungTableau ν → K) := by
  classical
  exact {
    toFun := fun f U => if hu : HasShape μ U then w (tail hs U hu) * f (extractPrefix h hs U hu)
      else 0
    map_add' := fun f g => funext fun U => by
      by_cases hu : HasShape μ U <;> simp [hu, mul_add]
    map_smul' := fun r f => funext fun U => by
      by_cases hu : HasShape μ U <;> simp [hu, mul_left_comm] }

theorem weighted_glue (w : Tail μ ν b → K) (f : StandardYoungTableau μ → K)
    (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    weighted h hs w f (glue h hs P S) = w S * f P := by
  classical
  change (if hu : HasShape μ (glue h hs P S) then
      w (tail hs (glue h hs P S) hu) * f (extractPrefix h hs (glue h hs P S) hu) else 0) = _
  rw [dite_eq_left (glue_hasShape h hs P S), prefix_glue, tail_glue]

theorem weighted_zero (w : Tail μ ν b → K) (f : StandardYoungTableau μ → K)
    (U : StandardYoungTableau ν) (hu : ¬ HasShape μ U) :
    weighted h hs w f U = 0 := by
  classical
  exact dite_eq_right hu

theorem weighted_injective (w : Tail μ ν b → K) (S : Tail μ ν b) (hw : w S ≠ 0) :
    Function.Injective (weighted h hs w) := by
  intro f g hef
  funext P
  have e := congrFun hef (glue h hs P S)
  rw [weighted_glue, weighted_glue] at e
  exact mul_left_cancel₀ hw e

private theorem action_weighted_zero (w : Tail μ ν b → K)
    (f : StandardYoungTableau μ → K) (U : StandardYoungTableau ν) (hu : ¬ HasShape μ U)
    (i : Fin (ν.card - 1)) (hi : i.val + 1 < μ.card ∨ μ.card ≤ i.val) :
    seminormalRep q ν (fun d hd _ => reg d hd) (T q i) (weighted h hs w f) U = 0 := by
  rw [seminormalRep_T_apply, weighted_zero h hs w f U hu, mul_zero, zero_add]
  split_ifs with hn
  · rw [mul_zero]
  · have hswap : ¬ HasShape μ (U.swap i (by omega) hn) :=
      mt (swap_hasShape_iff U hn hi).mp hu
    rw [weighted_zero h hs w f _ hswap, mul_zero, mul_zero]

theorem weighted_prefix_generator (w : Tail μ ν b → K) (i : Fin (μ.card - 1)) :
    action q reg hs (castAdd K q μ.card b (T q i)) ∘ₗ weighted h hs w =
      weighted h hs w ∘ₗ action q reg rfl (T q i) := by
  classical
  have hi : i.val + 1 < μ.card := by omega
  apply LinearMap.ext
  intro f
  funext U
  simp only [LinearMap.comp_apply, castAdd_T]
  have hx := action_T q reg hs (Fin.castLE (by omega) i)
  have hy := action_T q reg (δ := μ) rfl i
  rw [hx, hy]
  by_cases hu : HasShape μ U
  · let P := extractPrefix h hs U hu
    let S := tail hs U hu
    rw [← glue_prefix_tail h hs U hu]
    change seminormalRep q ν _ (T q ⟨i.val, by omega⟩) (weighted h hs w f) (glue h hs P S) =
      weighted h hs w (seminormalRep q μ _ (T q i) f) (glue h hs P S)
    rw [weighted_glue, seminormalRep_T_apply, seminormalRep_T_apply, weighted_glue]
    have hd := glue_prefix_distance h hs P S hi
    by_cases hn : |YoungTableau.axialDistance P.toTableau i hi| = 1
    · have hn' : |YoungTableau.axialDistance (glue h hs P S).toTableau i (by omega)| = 1 :=
        (congrArg abs hd).trans hn
      rw [dite_eq_left hn', dite_eq_left hn, hd]
      ring
    · have hn' : |YoungTableau.axialDistance (glue h hs P S).toTableau i (by omega)| ≠ 1 :=
        fun he => hn ((congrArg abs hd).symm.trans he)
      rw [dite_eq_right hn', dite_eq_right hn, glue_prefix_swap h hs P S hi hn, weighted_glue, hd]
      ring
  · rw [weighted_zero h hs w _ U hu]
    exact action_weighted_zero h hs q reg w f U hu _ (.inl hi)

theorem weighted_prefix (w : Tail μ ν b → K) (x : TypeAHeckeAlgebra K q μ.card) :
    action q reg hs (castAdd K q μ.card b x) ∘ₗ weighted h hs w =
      weighted h hs w ∘ₗ action q reg rfl x := by
  have hx : x ∈ Algebra.adjoin K (Set.range (T (n := μ.card) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact weighted_prefix_generator h hs q reg w i
  | algebraMap r =>
    refine LinearMap.ext fun f => ?_
    simp only [AlgHom.commutes, LinearMap.comp_apply, Module.algebraMap_end_apply, map_smul]
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | mul x y _ _ hx hy =>
    simp only [map_mul, Module.End.mul_eq_comp]
    rw [LinearMap.comp_assoc, hy, ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc]

/-- The exact scalar tail equations suffice for the placed tail generator on all tableaux. -/
theorem weighted_tail_generator (w : Tail μ ν b → K)
    (P₀ : StandardYoungTableau μ) (j : Fin (b - 1)) (hj : j.val + 1 < b)
    (hw : ∀ S : Tail μ ν b,
      let d := tailDistance S j hj
      seminormalDiag ((q : K) ^ 2) d * w S +
        (if hn : |d| = 1 then 0 else
          seminormalOffDiag ((q : K) ^ 2) d * w (tailSwap h hs P₀ S hj hn)) =
        (q : K) ^ 2 * w S) :
    action q reg hs (natAdd K q μ.card b (T q j)) ∘ₗ weighted h hs w =
      (q : K) • weighted h hs w := by
  classical
  apply LinearMap.ext
  intro f
  funext U
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, natAdd_T]
  have hx := action_T q reg hs ⟨μ.card + j.val, by omega⟩
  rw [hx]
  by_cases hu : HasShape μ U
  · let P := extractPrefix h hs U hu
    let S := tail hs U hu
    rw [← glue_prefix_tail h hs U hu]
    change seminormalRep q ν _ (T q ⟨μ.card + j.val, by omega⟩)
      (weighted h hs w f) (glue h hs P S) = (q : K) * weighted h hs w f (glue h hs P S)
    rw [seminormalRep_T_apply]
    simp only [weighted_glue]
    have hd := glue_tail_distance h hs P S hj
    have qQ : (↑q⁻¹ : K) * (q : K) ^ 2 = (q : K) := by
      rw [pow_two, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hs' := hw S
    dsimp only at hs'
    by_cases hn : |tailDistance S j hj| = 1
    · have hn' : |YoungTableau.axialDistance (glue h hs P S).toTableau (μ.card + j) (by omega)| = 1 :=
        (congrArg abs hd).trans hn
      rw [dite_eq_left hn, add_zero] at hs'
      rw [dite_eq_left hn', hd, add_zero]
      calc
        _ = ((↑q⁻¹ : K) * (seminormalDiag ((q : K) ^ 2) (tailDistance S j hj) * w S)) * f P := by ring
        _ = _ := by rw [hs', ← mul_assoc (↑q⁻¹ : K), qQ, mul_assoc]
    · have hn' : |YoungTableau.axialDistance (glue h hs P S).toTableau (μ.card + j) (by omega)| ≠ 1 :=
        fun he => hn ((congrArg abs hd).symm.trans he)
      rw [dite_eq_right hn] at hs'
      rw [dite_eq_right hn', glue_tail_swap h hs P P₀ S hj hn, weighted_glue, hd]
      calc
        _ = ((↑q⁻¹ : K) * (seminormalDiag ((q : K) ^ 2) (tailDistance S j hj) * w S +
              seminormalOffDiag ((q : K) ^ 2) (tailDistance S j hj) *
                w (tailSwap h hs P₀ S hj hn))) * f P := by ring
        _ = _ := by rw [hs', ← mul_assoc (↑q⁻¹ : K), qQ, mul_assoc]
  · rw [weighted_zero h hs w _ U hu, mul_zero]
    exact action_weighted_zero h hs q reg w f U hu _ (.inr (Nat.le_add_right ..))

end Action

section Horizontal

open scoped BigOperators

include h hs in
/-- Compact the row-reading labels of the outer tableau on the skew cells. -/
noncomputable def rowTail : Tail μ ν b := by
  classical
  let R := StandardYoungTableau.rowSuperstandard ν
  let f : SkewCell μ ν ↪ Fin ν.card :=
    ⟨fun c => R (outerCell c), fun c d e =>
      Subtype.ext (congrArg (fun z : ↥ν.cells => z.val) (R.injective e))⟩
  let F := (Finset.univ : Finset (SkewCell μ ν)).map f
  have hcard : F.card = b := by
    change ((Finset.univ : Finset (SkewCell μ ν)).map f).card = b
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe, Finset.card_sdiff_of_subset h]
    change ν.card - μ.card = b
    omega
  let E : SkewCell μ ν ≃ F := Equiv.ofBijective
    (fun c => ⟨f c, Finset.mem_map.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun c d e => f.injective (congrArg (fun z : ↥F => z.val) e), by
      intro y
      obtain ⟨c, _, hc⟩ := Finset.mem_map.mp y.property
      exact ⟨c, Subtype.ext hc⟩⟩
  let O := (F.orderIsoOfFin hcard).symm
  refine ⟨E.trans O.toEquiv, ?_, ?_⟩
  · intro c d hr hc
    exact O.strictMono (row_lt R (outerCell c) (outerCell d) hr hc)
  · intro c d hr hc
    exact O.strictMono (col_lt R (outerCell c) (outerCell d) hr hc)

private def RowInterlaces (μ ν : YoungDiagram) : Prop :=
  ∀ i, ν.rowLen (i + 1) ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i

private theorem interlaces_le (hstrip : RowInterlaces μ ν) : μ ≤ ν :=
  YoungDiagram.le_iff_forall_rowLen_le.mpr fun i => (hstrip i).2

private theorem strip_col_lt (hstrip : RowInterlaces μ ν) {c d : SkewCell μ ν}
    (hrow : c.val.1 < d.val.1) : d.val.2 < c.val.2 := by
  have hd := YoungDiagram.mem_iff_lt_rowLen.mp (Finset.mem_sdiff.mp d.property).1
  have hc : μ.rowLen c.val.1 ≤ c.val.2 := Nat.le_of_not_lt
    (fun e => (Finset.mem_sdiff.mp c.property).2 (YoungDiagram.mem_iff_lt_rowLen.mpr e))
  exact hd.trans_le ((ν.rowLen_anti _ _ hrow).trans ((hstrip c.val.1).1.trans hc))

private def contentGap (c d : SkewCell μ ν) : ℤ :=
  YoungDiagram.cellContent c.val - YoungDiagram.cellContent d.val

private theorem one_lt_contentGap (hstrip : RowInterlaces μ ν) {c d : SkewCell μ ν}
    (hrow : c.val.1 < d.val.1) : 1 < contentGap c d := by
  have hc := strip_col_lt hstrip hrow
  unfold contentGap YoungDiagram.cellContent
  omega

private theorem swapLabel_order_iff {j x y : ℕ}
    (hxy : ¬(x = j ∧ y = j + 1)) (hyx : ¬(y = j ∧ x = j + 1)) :
    swapLabel j x < swapLabel j y ↔ x < y := by
  unfold swapLabel
  split_ifs <;> omega

include h hs in
private theorem tail_distance_same_row (P : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b)
    (hr : (S.label.symm ⟨j, by omega⟩).val.1 = (S.label.symm ⟨j + 1, hj⟩).val.1) :
    tailDistance S j hj = 1 := by
  let U := glue h hs P S
  let c := S.label.symm ⟨j, by omega⟩
  let d := S.label.symm ⟨j + 1, hj⟩
  have hc : U.toTableau (outerCell c) = ⟨μ.card + j, by omega⟩ := Fin.ext
    ((glue_outer h hs P S c).trans (congrArg (μ.card + ·) (congrArg Fin.val (S.label.apply_symm_apply _))))
  have hd : U.toTableau (outerCell d) = ⟨μ.card + j + 1, by omega⟩ := Fin.ext
    ((glue_outer h hs P S d).trans ((congrArg (μ.card + ·)
      (congrArg Fin.val (S.label.apply_symm_apply _))).trans (Nat.add_assoc ..).symm))
  rw [← glue_tail_distance h hs P S hj]
  apply (U.axialDistance_eq_one_iff _ _).2
  rw [← hc, ← hd, YoungTableau.rowIndex_apply, YoungTableau.rowIndex_apply]
  exact hr.symm


private noncomputable def stripFactor {K : Type} [Field K] (Q : K) (S : Tail μ ν b)
    (p : SkewCell μ ν × SkewCell μ ν) : K :=
  if p.1.val.1 < p.2.val.1 ∧ S.label p.2 < S.label p.1 then
    additiveContent Q (contentGap p.1 p.2 + 1) / additiveContent Q (contentGap p.1 p.2)
  else 1

private noncomputable def stripWeight {K : Type} [Field K] (Q : K) (S : Tail μ ν b) : K :=
  ∏ p : SkewCell μ ν × SkewCell μ ν, stripFactor Q S p

private theorem content_ne_of_pos {K : Type} [Field K] (Q : K)
    (reg : ∀ d : ℕ, 0 < d → additiveContent Q (d : ℤ) ≠ 0) {D : ℤ} (hD : 0 < D) :
    additiveContent Q D ≠ 0 := by
  have he : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD.le
  have hn : 0 < D.toNat := by omega
  simpa only [he] using reg D.toNat hn

private theorem stripWeight_ne_zero {K : Type} [Field K] (Q : K)
    (reg : ∀ d : ℕ, 0 < d → additiveContent Q (d : ℤ) ≠ 0)
    (hstrip : RowInterlaces μ ν) (S : Tail μ ν b) : stripWeight Q S ≠ 0 := by
  classical
  unfold stripWeight
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨c, d⟩ _
  unfold stripFactor
  split_ifs with hp
  · have hD := one_lt_contentGap hstrip hp.1
    exact div_ne_zero (content_ne_of_pos Q reg (by omega)) (content_ne_of_pos Q reg (by omega))
  · exact one_ne_zero

private theorem stripFactors_erase_eq {K : Type} [Field K] (Q : K)
    (P : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) (hn : |tailDistance S j hj| ≠ 1)
    (u v : SkewCell μ ν) (huv : u.val.1 < v.val.1)
    (hlabs : ((S.label u).val = j ∧ (S.label v).val = j + 1) ∨
      ((S.label v).val = j ∧ (S.label u).val = j + 1)) :
    ∃ r : K, stripWeight Q S = stripFactor Q S (u, v) * r ∧
      stripWeight Q (tailSwap h hs P S hj hn) =
        stripFactor Q (tailSwap h hs P S hj hn) (u, v) * r := by
  classical
  let p := (u, v)
  let F := (Finset.univ : Finset (SkewCell μ ν × SkewCell μ ν)).erase p
  have he : ∏ z ∈ F, stripFactor Q (tailSwap h hs P S hj hn) z =
      ∏ z ∈ F, stripFactor Q S z := by
    apply Finset.prod_congr rfl
    rintro ⟨x, y⟩ hmem
    have hne : (x, y) ≠ (u, v) := (Finset.mem_erase.mp hmem).1
    by_cases hrow : x.val.1 < y.val.1
    · have hne' : (x, y) ≠ (v, u) := by
        intro e
        have e₁ := congrArg (fun z : SkewCell μ ν × SkewCell μ ν => z.1.val.1) e
        have e₂ := congrArg (fun z : SkewCell μ ν × SkewCell μ ν => z.2.val.1) e
        change x.val.1 = v.val.1 at e₁
        change y.val.1 = u.val.1 at e₂
        omega
      have hlabel : ∀ x y : SkewCell μ ν, (S.label x).val = (S.label y).val → x = y :=
        fun x y e => S.label.injective (Fin.ext e)
      have hforward : ¬ ((S.label x).val = j ∧ (S.label y).val = j + 1) := by
        rintro ⟨hx, hy⟩
        rcases hlabs with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact hne (Prod.ext (hlabel x u (hx.trans hu.symm)) (hlabel y v (hy.trans hv.symm)))
        · exact hne' (Prod.ext (hlabel x v (hx.trans hv.symm)) (hlabel y u (hy.trans hu.symm)))
      have hbackward : ¬ ((S.label y).val = j ∧ (S.label x).val = j + 1) := by
        rintro ⟨hy, hx⟩
        rcases hlabs with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact hne' (Prod.ext (hlabel x v (hx.trans hv.symm)) (hlabel y u (hy.trans hu.symm)))
        · exact hne (Prod.ext (hlabel x u (hx.trans hu.symm)) (hlabel y v (hy.trans hv.symm)))
      simp only [stripFactor, hrow, true_and, Fin.lt_def, tailSwap_val,
        swapLabel_order_iff hbackward hforward]
    · simp [stripFactor, hrow]
  refine ⟨∏ z ∈ F, stripFactor Q S z, ?_, ?_⟩
  · exact (Finset.mul_prod_erase _ _ (Finset.mem_univ p)).symm
  · rw [← he]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ p)).symm

private theorem stripFactor_forward {K : Type} [Field K] (Q : K)
    (P : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) (hn : |tailDistance S j hj| ≠ 1)
    (u v : SkewCell μ ν) (huv : u.val.1 < v.val.1)
    (hu : (S.label u).val = j) (hv : (S.label v).val = j + 1) :
    stripFactor Q S (u, v) = 1 ∧
      stripFactor Q (tailSwap h hs P S hj hn) (u, v) =
        additiveContent Q (contentGap u v + 1) / additiveContent Q (contentGap u v) := by
  simp [stripFactor, huv, Fin.lt_def, tailSwap_val, hu, hv, swapLabel]

private theorem stripFactor_backward {K : Type} [Field K] (Q : K)
    (P : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) (hn : |tailDistance S j hj| ≠ 1)
    (u v : SkewCell μ ν) (huv : u.val.1 < v.val.1)
    (hv : (S.label v).val = j) (hu : (S.label u).val = j + 1) :
    stripFactor Q S (u, v) =
        additiveContent Q (contentGap u v + 1) / additiveContent Q (contentGap u v) ∧
      stripFactor Q (tailSwap h hs P S hj hn) (u, v) = 1 := by
  simp [stripFactor, huv, Fin.lt_def, tailSwap_val, hu, hv, swapLabel]


-- Coefficient identity from FullKernelSupportAudit.lean.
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


private theorem stripWeight_eigen {K : Type} [Field K] (Q : K) (hQ : Q ≠ 0)
    (reg : ∀ d : ℕ, 0 < d → additiveContent Q (d : ℤ) ≠ 0)
    (hstrip : RowInterlaces μ ν) (P : StandardYoungTableau μ) (S : Tail μ ν b)
    {j : ℕ} (hj : j + 1 < b) :
    let d := tailDistance S j hj
    seminormalDiag Q d * stripWeight Q S +
      (if hn : |d| = 1 then 0 else
        seminormalOffDiag Q d * stripWeight Q (tailSwap h hs P S hj hn)) =
      Q * stripWeight Q S := by
  dsimp only
  let c := S.label.symm ⟨j, by omega⟩
  let d := S.label.symm ⟨j + 1, hj⟩
  have hc : (S.label c).val = j := congrArg Fin.val (S.label.apply_symm_apply _)
  have hd : (S.label d).val = j + 1 := congrArg Fin.val (S.label.apply_symm_apply _)
  rcases lt_trichotomy c.val.1 d.val.1 with hr | hr | hr
  · let D := contentGap c d
    have hD : 1 < D := one_lt_contentGap hstrip hr
    have he : tailDistance S j hj = -D := by
      change YoungDiagram.cellContent d.val - YoungDiagram.cellContent c.val = -(contentGap c d)
      unfold contentGap
      ring
    have hn : |tailDistance S j hj| ≠ 1 := by
      rw [he, abs_of_neg (show -D < 0 by omega)]
      omega
    obtain ⟨r, hcur, hnext⟩ := stripFactors_erase_eq h hs Q P S hj hn c d hr (.inl ⟨hc, hd⟩)
    obtain ⟨hfcur, hfnext⟩ := stripFactor_forward h hs Q P S hj hn c d hr hc hd
    rw [hfcur, one_mul] at hcur
    rw [hfnext] at hnext
    have hratio := (horizontal_swap_ratios Q hQ D hD
      (content_ne_of_pos Q reg (by omega)) (content_ne_of_pos Q reg (by omega))).1
    rw [dite_eq_right hn, he, hcur, hnext]
    change seminormalDiag Q (-D) * r + seminormalOffDiag Q (-D) *
      (additiveContent Q (D + 1) / additiveContent Q D * r) = Q * r
    rw [← mul_assoc, ← add_mul, hratio]
  · have he := tail_distance_same_row h hs P S hj hr
    have hn : |tailDistance S j hj| = 1 := by rw [he, abs_one]
    rw [dite_eq_left hn, he, seminormalDiag_one, add_zero]
  · let D := contentGap d c
    have hD : 1 < D := one_lt_contentGap hstrip hr
    have he : tailDistance S j hj = D := rfl
    have hn : |tailDistance S j hj| ≠ 1 := by
      rw [he, abs_of_pos (show 0 < D by omega)]
      omega
    obtain ⟨r, hcur, hnext⟩ := stripFactors_erase_eq h hs Q P S hj hn d c hr (.inr ⟨hc, hd⟩)
    obtain ⟨hfcur, hfnext⟩ := stripFactor_backward h hs Q P S hj hn d c hr hc hd
    rw [hfcur] at hcur
    rw [hfnext, one_mul] at hnext
    have hz := content_ne_of_pos Q reg (D := D) (by omega)
    have hz' := content_ne_of_pos Q reg (D := D + 1) (by omega)
    have hratio := (horizontal_swap_ratios Q hQ D hD hz hz').2
    let F := additiveContent Q (D + 1) / additiveContent Q D
    let G := additiveContent Q D / additiveContent Q (D + 1)
    have hcancel : G * F = 1 := by
      dsimp only [F, G]
      field_simp [hz, hz']
    rw [dite_eq_right hn, he, hcur, hnext]
    change seminormalDiag Q D * (F * r) + seminormalOffDiag Q D * r = Q * (F * r)
    calc
      _ = (seminormalDiag Q D + seminormalOffDiag Q D * G) * (F * r) := by
        rw [add_mul, mul_assoc (seminormalOffDiag Q D), ← mul_assoc G, hcancel, one_mul]
      _ = _ := by rw [hratio]

theorem horizontalStripIntertwiner {K : Type} [Field K] (q : Kˣ)
    (reg : ∀ d : ℕ, 0 < d → additiveContent ((q : K) ^ 2) (d : ℤ) ≠ 0)
    (a b : ℕ) (μ ν : YoungDiagram) (ha : a = μ.card) (hab : a + b = ν.card)
    (hstrip : ∀ i : ℕ, ν.rowLen (i + 1) ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i) :
    ∃ L : (StandardYoungTableau μ → K) →ₗ[K] (StandardYoungTableau ν → K),
      Function.Injective L ∧
      (∀ x : TypeAHeckeAlgebra K q a, action q reg hab (castAdd K q a b x) ∘ₗ L =
        L ∘ₗ action q reg ha x) ∧
      (∀ j : Fin (b - 1), action q reg hab (natAdd K q a b (T q j)) ∘ₗ L = (q : K) • L) := by
  subst a
  let H := interlaces_le hstrip
  let w : Tail μ ν b → K := stripWeight ((q : K) ^ 2)
  let S := rowTail H hab
  let P := StandardYoungTableau.rowSuperstandard μ
  refine ⟨weighted H hab w, weighted_injective H hab w S (stripWeight_ne_zero _ reg hstrip S),
    weighted_prefix H hab q reg w, ?_⟩
  intro j
  have hj : j.val + 1 < b := by omega
  exact weighted_tail_generator H hab q reg w P j hj
    (fun S => stripWeight_eigen H hab _ (pow_ne_zero 2 q.ne_zero) reg hstrip P S hj)

end Horizontal
end FullKernelProof.FixedTail

#print axioms FullKernelProof.FixedTail.coordinates
#print axioms FullKernelProof.FixedTail.glue_prefix_swap
#print axioms FullKernelProof.FixedTail.glue_tail_swap
#print axioms FullKernelProof.FixedTail.weighted_prefix
#print axioms FullKernelProof.FixedTail.weighted_tail_generator
#print axioms FullKernelProof.FixedTail.horizontalStripIntertwiner
