import HorizontalTail
import FixedTail
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import Mathlib.Data.Finset.Sort

namespace FullKernelProof.FixedTail

open TauCeti TauCeti.TypeAHeckeAlgebra FullKernelHorizontalTail

noncomputable section

variable {μ lam : YoungDiagram}

/-- Rank the skew cells by the ambient row-superstandard tableau. Strict
row and column order survive restricting to the skew finset and reindexing
it by its sorted labels. -/
def availableTail (hle : μ ≤ lam) {b : ℕ} (hab : μ.card + b = lam.card) : Tail μ lam b := by
  classical
  let R := StandardYoungTableau.rowSuperstandard lam
  let s : Finset (Fin lam.card) := Finset.univ.filter (fun i => (R.toTableau.symm i).val ∉ μ)
  let E : SkewCell μ lam ≃ ↥s := {
    toFun := fun c => ⟨R (outerCell c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← StandardYoungTableau.toTableau_apply, Equiv.symm_apply_apply]
      change c.val ∉ μ.cells
      exact (Finset.mem_sdiff.mp c.property).2⟩⟩
    invFun := fun i =>
      ⟨(R.toTableau.symm i.val).val, Finset.mem_sdiff.mpr
        ⟨(R.toTableau.symm i.val).property, (Finset.mem_filter.mp i.property).2⟩⟩
    left_inv := fun c => Subtype.ext (by
      simp only [← StandardYoungTableau.toTableau_apply, Equiv.symm_apply_apply]
      rfl)
    right_inv := fun i => Subtype.ext (by
      change R.toTableau (R.toTableau.symm i.val) = i.val
      rw [Equiv.apply_symm_apply]) }
  have hs : s.card = b := by
    have hcount : (lam.cells \ μ.cells).card = s.card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr E
    have hdiff : (lam.cells \ μ.cells).card + μ.card = lam.card :=
      Finset.card_sdiff_add_card_eq_card (show μ.cells ⊆ lam.cells from hle)
    omega
  let F := (s.orderIsoOfFin hs).symm
  exact {
    label := E.trans F.toEquiv
    row_lt := fun ⟨⟨i, j⟩, hc⟩ ⟨⟨i', j'⟩, hd⟩ heq hlt => by
      change i = i' at heq
      subst i'
      apply F.strictMono
      exact R.row_strict hlt (Finset.mem_sdiff.mp hd).1
    col_lt := fun ⟨⟨i, j⟩, hc⟩ ⟨⟨i', j'⟩, hd⟩ hlt heq => by
      change j = j' at heq
      subst j'
      apply F.strictMono
      exact R.col_strict hlt (Finset.mem_sdiff.mp hd).1 }

/-- Interpret the ambient product on the actual fixed-tail carrier. -/
def tailWeight {K : Type} [Field K] (Q : K) (hle : μ ≤ lam) {b : ℕ}
    (hab : μ.card + b = lam.card) (S : Tail μ lam b) : K :=
  weight Q μ (glue hle hab (StandardYoungTableau.rowSuperstandard μ) S)

theorem weight_glue {K : Type} [Field K] (Q : K) (hle : μ ≤ lam) {b : ℕ}
    (hab : μ.card + b = lam.card) (P : StandardYoungTableau μ) (S : Tail μ lam b) :
    weight Q μ (glue hle hab P S) = tailWeight Q hle hab S := by
  classical
  unfold weight tailWeight
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := mem_crossRows.mp hp
  let c : SkewCell μ lam := ⟨p.1.val, Finset.mem_sdiff.mpr ⟨p.1.property, hp'.1⟩⟩
  let d : SkewCell μ lam := ⟨p.2.val, Finset.mem_sdiff.mpr ⟨p.2.property, hp'.2.1⟩⟩
  change (if glue hle hab P S (outerCell d) < glue hle hab P S (outerCell c)
    then factor Q p else 1) =
    (if glue hle hab (StandardYoungTableau.rowSuperstandard μ) S (outerCell d) <
        glue hle hab (StandardYoungTableau.rowSuperstandard μ) S (outerCell c)
      then factor Q p else 1)
  simp only [Fin.lt_def, glue_outer]

theorem tailWeight_nonzero {K : Type} [Field K] {q : Kˣ} (reg : Regular q)
    (h : Interlaces μ lam) (hle : μ ≤ lam) {b : ℕ} (hab : μ.card + b = lam.card)
    (S : Tail μ lam b) : tailWeight ((q : K) ^ 2) hle hab S ≠ 0 :=
  weight_ne_zero reg h _

theorem tailWeight_equation {K : Type} [Field K] {q : Kˣ} (reg : Regular q)
    (h : Interlaces μ lam) (hle : μ ≤ lam) {b : ℕ} (hab : μ.card + b = lam.card)
    (S : Tail μ lam b) {j : ℕ} (hj : j + 1 < b) :
    let Q := (q : K) ^ 2
    let d := tailDistance S j hj
    let w := tailWeight Q hle hab
    let P := StandardYoungTableau.rowSuperstandard μ
    seminormalDiag Q d * w S +
      (if hn : |d| = 1 then 0 else seminormalOffDiag Q d * w (tailSwap hle hab P S hj hn)) =
      Q * w S := by
  dsimp only
  let P := StandardYoungTableau.rowSuperstandard μ
  let U := glue hle hab P S
  have hdist := glue_tail_distance hle hab P S hj
  have hcalc := mul_diag_weight reg h U (glue_hasShape hle hab P S)
    (k := μ.card + j) (by omega) (Nat.le_add_right ..)
  dsimp only at hcalc
  split_ifs with hn
  · have hU : |YoungTableau.axialDistance U.toTableau (μ.card + j) (by omega)| = 1 :=
      (congrArg abs hdist).trans hn
    rw [dite_eq_left hU, hdist] at hcalc
    exact hcalc
  · have hU : |YoungTableau.axialDistance U.toTableau (μ.card + j) (by omega)| ≠ 1 :=
      fun hm => hn ((congrArg abs hdist).symm.trans hm)
    rw [dite_eq_right hU, hdist, glue_tail_swap hle hab P P S hj hn] at hcalc
    exact hcalc

private theorem le_of_interlaces (h : Interlaces μ lam) : μ ≤ lam :=
  fun _ hc => YoungDiagram.mem_iff_lt_rowLen.mpr
    ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (h _).2)

theorem horizontalTailIntertwiner {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    (a b : ℕ) (μ lam : YoungDiagram) (ha : a = μ.card) (hab : a + b = lam.card)
    (h : Interlaces μ lam) :
    let H := TypeAHeckeAlgebra K q
    let source := (seminormalRep q μ (fun d hd _ => reg d hd)).comp
      (AlgEquiv.cast (R := K) (A := H) ha).toAlgHom
    let ambient := (seminormalRep q lam (fun d hd _ => reg d hd)).comp
      (AlgEquiv.cast (R := K) (A := H) hab).toAlgHom
    ∃ L : (StandardYoungTableau μ → K) →ₗ[K] (StandardYoungTableau lam → K),
      Function.Injective L ∧
      (∀ x : H a, ambient (castAdd K q a b x) ∘ₗ L = L ∘ₗ source x) ∧
      (∀ j : Fin (b - 1), ambient (natAdd K q a b (T q j)) ∘ₗ L = (q : K) • L) := by
  subst a
  let hle := le_of_interlaces h
  let S := availableTail hle hab
  let w := tailWeight ((q : K) ^ 2) hle hab
  refine ⟨weighted hle hab w, weighted_injective hle hab w S
    (tailWeight_nonzero reg h hle hab S), ?_, ?_⟩
  · intro x
    exact weighted_prefix hle hab q reg w x
  · intro j
    have hj : j.val + 1 < b := by have := j.isLt; omega
    exact weighted_tail_generator hle hab q reg w
      (StandardYoungTableau.rowSuperstandard μ) j hj
      (fun S => tailWeight_equation reg h hle hab S hj)

#print axioms availableTail
#print axioms tailWeight_nonzero
#print axioms weight_glue
#print axioms tailWeight_equation
#print axioms horizontalTailIntertwiner

end

end FullKernelProof.FixedTail
