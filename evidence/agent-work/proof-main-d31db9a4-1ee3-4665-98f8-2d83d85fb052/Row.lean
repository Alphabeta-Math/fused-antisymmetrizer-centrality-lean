import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.MinimalKernelSpectrum
import FusedCentrality.ParabolicSymmetrizer
namespace MinimalGeneration

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup TauCeti.YoungTableau
open MinimalSpectrum
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

open private block_poincare from FusedCentrality.ParabolicSymmetrizer

private theorem rowReading {μ : YoungDiagram} {c : ℕ} (hμ : μ.colLen 0 ≤ c)
    (k : Fin c → ℕ) (hk : ∀ i, k i = μ.rowLen i)
    (h : (∑ i, k i) = μ.card) (ij : (i : Fin c) × Fin (k i)) :
    let box : ↥μ.cells := ⟨(ij.1.val, ij.2.val),
      YoungDiagram.mem_iff_lt_rowLen.mpr ((hk ij.1) ▸ ij.2.isLt)⟩
    (StandardYoungTableau.rowSuperstandard μ) box =
      Fin.cast h (finSigmaFinEquiv ij) := by
  dsimp only
  apply Fin.ext
  rw [StandardYoungTableau.rowSuperstandard_apply_val, YoungDiagram.readingIndex_def,
    Fin.val_cast, finSigmaFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
  simp only [hk, Fin.val_castLE]

private theorem row_generator (reg : Regular q) {μ : YoungDiagram} {c : ℕ}
    (hμ : μ.colLen 0 ≤ c) (k : Fin c → ℕ) (hk : ∀ i, k i = μ.rowLen i)
    (h : (∑ i, k i) = μ.card) (i : Fin (μ.card - 1))
    (hi : blockColour k (Fin.cast h.symm (strand i)) =
      blockColour k (Fin.cast h.symm (strandSucc i))) :
    rep q reg μ (T q i) (Pi.single (StandardYoungTableau.rowSuperstandard μ) (1 : K)) =
      (q : K) • Pi.single (StandardYoungTableau.rowSuperstandard μ) (1 : K) := by
  classical
  let t := StandardYoungTableau.rowSuperstandard μ
  let coord (j : Fin μ.card) := (finSigmaFinEquiv (n := k)).symm (Fin.cast h.symm j)
  have hb (j : Fin μ.card) :
      rowIndex t.toTableau j = (coord j).1.val ∧ colIndex t.toTableau j = (coord j).2.val := by
    let p := coord j
    let box : ↥μ.cells := ⟨(p.1.val, p.2.val),
      YoungDiagram.mem_iff_lt_rowLen.mpr ((hk p.1) ▸ p.2.isLt)⟩
    have ht : t box = j := by
      have hj := rowReading hμ k hk h p
      change t box = Fin.cast h (finSigmaFinEquiv p) at hj
      simpa [p, coord] using hj
    have hs : t.toTableau.symm j = box := by
      rw [← ht]
      exact t.toTableau.symm_apply_apply _
    unfold rowIndex colIndex
    rw [hs]
    exact ⟨rfl, rfl⟩
  have hrow : (coord (strand i)).1 = (coord (strandSucc i)).1 := hi
  have hd : axialDistance t.toTableau i.val (by have := i.isLt; omega) = 1 := by
    have h₀ := hb (strand i)
    have h₁ := hb (strandSucc i)
    have step (j : Fin μ.card) :
        j.val = (∑ a : Fin (coord j).1, k (Fin.castLE (coord j).1.isLt.le a)) +
          (coord j).2.val := by
      simpa [coord] using
        finSigmaFinEquiv_apply ((finSigmaFinEquiv (n := k)).symm (Fin.cast h.symm j))
    have hs₀ := step (strand i)
    have hs₁ := step (strandSucc i)
    simp only [val_strand, val_strandSucc] at hs₀ hs₁
    have hsums :
        (∑ a : Fin (coord (strand i)).1, k (Fin.castLE (coord (strand i)).1.isLt.le a)) =
        (∑ a : Fin (coord (strandSucc i)).1, k (Fin.castLE (coord (strandSucc i)).1.isLt.le a)) :=
      congrArg (fun b : Fin c => ∑ a : Fin b, k (Fin.castLE b.isLt.le a)) hrow
    rw [axialDistance_def, labelContent_eq_colIndex_sub_rowIndex, labelContent_eq_colIndex_sub_rowIndex]
    change (colIndex t.toTableau (strandSucc i) : ℤ) - (rowIndex t.toTableau (strandSucc i) : ℤ) -
      ((colIndex t.toTableau (strand i) : ℤ) - (rowIndex t.toTableau (strand i) : ℤ)) = 1
    rw [h₀.1, h₀.2, h₁.1, h₁.2, hrow]
    omega
  rw [seminormalRep_T_single_of_abs_eq_one i t (by rw [hd]; decide), hd, seminormalDiag_one]
  simp [pow_succ, ← mul_assoc]

private abbrev rowSum {c : ℕ} (k : Fin c → ℕ) : H q (∑ i, k i) :=
  let P := fiberSubgroup (blockColour k)
  letI := Fintype.ofFinite P
  ∑ p : P, (q : K) ^ (permCoxeterSystem (∑ i, k i)).length p.val •
    Tw q (permCoxeterSystem (∑ i, k i)) p.val

-- The row composition may have trailing zero parts. Its parabolic and word
-- comparison have no positivity hypothesis. Reduced products (Alphabeta Math
-- steps 1.1 and 2.1) extend the single-generator eigenvalue to the weighted sum.
private theorem row_sum_nonzero (reg : Regular q) {μ : YoungDiagram} {c : ℕ}
    (hμ : μ.colLen 0 ≤ c) (k : Fin c → ℕ) (hk : ∀ i, k i = μ.rowLen i)
    (h : (∑ i, k i) = μ.card) :
    rep q reg μ ((AlgEquiv.cast (R := K) (A := H q) h) (rowSum q k)) ≠ 0 := by
  classical
  let n := ∑ i, k i
  let cs := permCoxeterSystem n
  let F := blockColour k
  let J := generatorSet F
  let P := fiberSubgroup F
  letI := Fintype.ofFinite P
  let R := (rep q reg μ).comp (AlgEquiv.cast (R := K) (A := H q) h).toAlgHom
  let t := StandardYoungTableau.rowSuperstandard μ
  let v := Pi.single t (1 : K)
  have hv (i : Fin (n - 1)) (hi : i ∈ J) : R (T q i) v = (q : K) • v := by
    let j : Fin (μ.card - 1) := Fin.cast (congrArg (· - 1) h) i
    have hs : Fin.cast h.symm (strand j) = strand i := Fin.ext rfl
    have ht : Fin.cast h.symm (strandSucc j) = strandSucc i := Fin.ext rfl
    change rep q reg μ ((AlgEquiv.cast (R := K) (A := H q) h) (T q i)) v = _
    rw [cast_T]
    apply row_generator q reg hμ k hk h j
    rwa [hs, ht]
  have hprod (w : List (Fin (n - 1))) (hw : ∀ i ∈ w, i ∈ J) :
      R ((w.map (T q)).prod) v = (q : K) ^ w.length • v := by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, mul_apply_eq_comp]
      rw [ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)), map_smul,
        hv i (hw i (List.mem_cons_self ..)), smul_smul, pow_succ]
  have hb (p : P) : R (Tw q cs p.val) v = (q : K) ^ cs.length p.val • v := by
    have hp : p.val ∈ cs.parabolic J := (blockColour_parabolic k).symm ▸ p.property
    obtain ⟨w, hred, hw, heq⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hp
    rw [← heq, Tw_wordProd cs hred, hprod w hw, hred.eq]
  have hw : R (rowSum q k) v =
      (∏ i, ∏ j ∈ Finset.range (k i), additiveContent ((q : K)^2) ((j + 1 : ℕ) : ℤ)) • v := by
    change R (∑ p : P, (q : K) ^ cs.length p.val • Tw q cs p.val) v = _
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_smul,
      ← pow_add, ← two_mul, ← pow_mul, ← Finset.sum_smul, additiveContent_natCast]
    exact congrArg (· • v) (block_poincare k ((q : K)^2))
  intro hz
  change R (rowSum q k) = 0 at hz
  rw [hz, LinearMap.zero_apply] at hw
  have hp := Finset.prod_ne_zero_iff.mpr (fun i _ =>
    Finset.prod_ne_zero_iff.mpr (fun j _ => reg (j + 1) (j.succ_pos)))
  apply hp
  simpa [v] using (congrFun hw t).symm

end
end MinimalGeneration
