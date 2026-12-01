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

set_option maxHeartbeats 2000000

namespace MinimalGeneration

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup TauCeti.YoungTableau
open MinimalSpectrum
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- A nonzero entry of a matrix component in the kernel forces its block identity
into the kernel, by multiplication with matrix units. -/
private theorem block_identity_killed {n : ℕ} {S : Type*} [Ring S]
    (f : (∀ a : Nat.Partition n, Matrix (Tableau n a) (Tableau n a) K) →+* S)
    (x : ∀ a : Nat.Partition n, Matrix (Tableau n a) (Tableau n a) K) (hx : f x = 0)
    (a : Nat.Partition n) (ha : x a ≠ 0) :
    f (Pi.single a (1 : Matrix (Tableau n a) (Tableau n a) K)) = 0 := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, x a i j ≠ 0 := by
    by_contra! h
    exact ha (Matrix.ext h)
  have hd (t : Tableau n a) : f (Pi.single a (Matrix.single t t (1 : K))) = 0 := by
    have he :
        Pi.single a (Matrix.single t t (1 : K)) =
          Pi.single a (Matrix.single t i (x a i j)⁻¹) * x *
            Pi.single a (Matrix.single j t (1 : K)) := by
      rw [← Pi.single_mul_left, ← Pi.single_mul, Matrix.single_mul_mul_single,
        inv_mul_cancel₀ hij, one_mul]
    rw [he, map_mul, map_mul, hx, mul_zero, zero_mul]
  have hsum : Pi.single a (1 : Matrix (Tableau n a) (Tableau n a) K) =
      ∑ t : Tableau n a, (Pi.single a (Matrix.single t t (1 : K)) : ∀ b : Nat.Partition n, Matrix (Tableau n b) (Tableau n b) K) := by
    funext b
    rw [Finset.sum_apply]
    by_cases h : b = a
    · subst b
      simp only [Pi.single_eq_same, Matrix.sum_single_one]
    · simp only [Pi.single_eq_of_ne h, Finset.sum_const_zero]
  rw [hsum, map_sum]
  exact Finset.sum_eq_zero (fun t _ => hd t)

end
end MinimalGeneration
namespace MinimalGeneration

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup TauCeti.YoungTableau
open MinimalSpectrum
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

open private block_poincare from FusedCentrality.ParabolicSymmetrizer

private theorem rowReading {μ : YoungDiagram} {c : ℕ}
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
    (k : Fin c → ℕ) (hk : ∀ i, k i = μ.rowLen i)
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
      have hj := rowReading k hk h p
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
    rw [h₀.1, h₀.2, h₁.1, h₁.2]
    have hrowVal := congrArg Fin.val hrow
    omega
  rw [seminormalRep_T_single_of_abs_eq_one i t (by rw [hd]; decide), hd, seminormalDiag_one]
  simp [pow_succ, t]

private abbrev rowSum {c : ℕ} (k : Fin c → ℕ) : H q (∑ i, k i) :=
  let P := fiberSubgroup (blockColour k)
  letI := Fintype.ofFinite P
  ∑ p : P, (q : K) ^ (permCoxeterSystem (∑ i, k i)).length p.val •
    Tw q (permCoxeterSystem (∑ i, k i)) p.val

-- The row composition may have trailing zero parts. Its parabolic and word
-- comparison have no positivity hypothesis. Reduced products (Alphabeta Math
-- steps 1.1 and 2.1) extend the single-generator eigenvalue to the weighted sum.
private theorem row_sum_nonzero (reg : Regular q) {μ : YoungDiagram} {c : ℕ}
    (k : Fin c → ℕ) (hk : ∀ i, k i = μ.rowLen i)
    (h : (∑ i, k i) = μ.card) :
    rep q reg μ ((AlgEquiv.cast (R := K) (A := H q) h) (rowSum q k)) ≠ 0 := by
  classical
  let n := ∑ i, k i
  let cs := permCoxeterSystem n
  let F := blockColour k
  let J := generatorSet F
  let P := fiberSubgroup F
  let := Fintype.ofFinite P
  let R := (rep q reg μ).comp (AlgEquiv.cast (R := K) (A := H q) h).toAlgHom
  let t := StandardYoungTableau.rowSuperstandard μ
  let v : StandardYoungTableau μ → K := Pi.single t 1
  have hv (i : Fin (n - 1)) (hi : i ∈ J) : R (T q i) v = (q : K) • v := by
    let j : Fin (μ.card - 1) := Fin.cast (congrArg (· - 1) h) i
    have hs : Fin.cast h.symm (strand j) = strand i := Fin.ext rfl
    have ht : Fin.cast h.symm (strandSucc j) = strandSucc i := Fin.ext rfl
    change rep q reg μ ((AlgEquiv.cast (R := K) (A := H q) h) (T q i)) v = _
    rw [cast_T]
    apply row_generator q reg k hk h j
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
    exact congrArg (· • v) (by simpa only [pow_mul] using block_poincare k ((q : K)^2))
  intro hz
  change R (rowSum q k) = 0 at hz
  rw [hz, LinearMap.zero_apply] at hw
  have hp : (∏ i, ∏ j ∈ Finset.range (k i),
      additiveContent ((q : K)^2) ((j + 1 : ℕ) : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ =>
    Finset.prod_ne_zero_iff.mpr (fun j _ => reg (j + 1) (j.succ_pos)))
  apply hp
  simpa [v] using (congrFun hw t).symm

end
end MinimalGeneration
namespace MinimalGeneration

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup TauCeti.YoungTableau
open MinimalSpectrum
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

open private cast_a matrix_rho from FusedCentrality.MinimalKernelSpectrum

/-- The central identity of a partition block in the actual Hecke algebra. -/
abbrev blockIdentity (reg : Regular q) (n : ℕ) (lam : Nat.Partition n) : H q n :=
  (split q reg n).symm (Pi.single lam 1)

-- The word-model implementation of CP v1 Theorem 8.3(1). The row sum
-- detects every permitted block using an actual orbit inside the word module.
-- Reuse the minimum-coset comparison (Alphabeta Math steps 1.2 and 3.1)
-- and the block Poincaré sum from the compiled ParabolicSymmetrizer proof.
private theorem blockIdentity_acts_ne_zero (reg : Regular q) {n c : ℕ}
    (lam : Nat.Partition n) (hAllowed : (YoungDiagram.ofPartition lam).colLen 0 ≤ c) :
    jimbo (Fin c) q (blockIdentity q reg n lam) ≠ 0 := by
  classical
  let μ := YoungDiagram.ofPartition lam
  let k : Fin c → ℕ := fun i => μ.rowLen i
  have hk : (∑ i, k i) = μ.card := by
    rw [μ.card_eq_sum_range_rowLen hAllowed, ← Fin.sum_univ_eq_sum_range]
  have hcard : μ.card = n := YoungDiagram.card_ofPartition lam
  let n' := ∑ i, k i
  let f := blockColour k
  let z := (AlgEquiv.cast (R := K) (A := H q) (hk.trans hcard).symm)
    (blockIdentity q reg n lam)
  have hz : ((rep q reg μ).comp (AlgEquiv.cast (R := K) (A := H q) hk).toAlgHom) z = 1 := by
    have hn : rho q reg n lam (blockIdentity q reg n lam) = 1 := by
      rw [← matrix_rho, blockIdentity, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
      exact map_one (Matrix.toLinAlgEquiv' : Matrix (Tableau n lam) (Tableau n lam) K ≃ₐ[K] _)
    have hcast (n₁ n₂ n₃ : ℕ) (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (x : H q n₁) :
        (AlgEquiv.cast (R := K) (A := H q) h₂)
          ((AlgEquiv.cast (R := K) (A := H q) h₁) x) =
            (AlgEquiv.cast (R := K) (A := H q) (h₁.trans h₂)) x := by
      subst n₂ n₃
      rfl
    change rep q reg μ ((AlgEquiv.cast (R := K) (A := H q) hk)
      ((AlgEquiv.cast (R := K) (A := H q) (hk.trans hcard).symm)
        (blockIdentity q reg n lam))) = 1
    rw [hcast]
    exact hn
  let v : wordIdeal q f :=
    ⟨rowSum q k, by simpa only [one_smul] using blockIdempotent_mem_wordIdeal q k (1 : K)⟩
  intro hzero
  have hzj : jimbo (Fin c) q z = 0 := by
    have htransport (n₁ n₂ : ℕ) (h : n₁ = n₂) (x : H q n₁)
        (hx : jimbo (Fin c) q x = 0) :
        jimbo (Fin c) q ((AlgEquiv.cast (R := K) (A := H q) h) x) = 0 := by
      subst n₂
      exact hx
    exact htransport n n' (hk.trans hcard).symm _ hzero
  have hw := wordMap_intertwines q f (blockColour_parabolic k) (blockColour_mono k) z v
  rw [hzj, LinearMap.zero_apply] at hw
  have h := wordMap_injective q f (blockColour_parabolic k) (hw.symm.trans (map_zero _).symm)
  have hv : z * rowSum q k = 0 := congrArg Subtype.val h
  let R := (rep q reg μ).comp (AlgEquiv.cast (R := K) (A := H q) hk).toAlgHom
  have hR := congrArg R hv
  rw [map_mul, map_zero, hz, one_mul] at hR
  exact row_sum_nonzero q reg k (fun _ => rfl) hk hR

/-- Schur–Weyl height cutoff for the actual Jimbo word operator, at every
strand count, with all allowed parameters covered by regularity. -/
theorem jimbo_eq_zero_iff (reg : Regular q) {n c : ℕ} (x : H q n) :
    jimbo (Fin c) q x = 0 ↔
      ∀ lam : Nat.Partition n, (YoungDiagram.ofPartition lam).colLen 0 ≤ c →
        split q reg n x lam = 0 := by
  classical
  let A := split q reg n
  let J := jimbo (Fin c) q (n := n)
  let F := J.toRingHom.comp A.symm.toRingEquiv.toRingHom
  have hF (x : H q n) : F (A x) = J x := by
    change J (A.symm (A x)) = _
    rw [AlgEquiv.symm_apply_apply]
  constructor
  · intro hx lam hlam
    by_contra h
    apply blockIdentity_acts_ne_zero q reg lam hlam
    exact block_identity_killed (n := n) F (A x) ((hF x).trans hx) lam h
  · intro hx
    have hk (lam : Nat.Partition n) : F (Pi.single lam (A x lam)) = 0 := by
      by_cases hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ c
      · rw [show A x lam = 0 from hx lam hlam, Pi.single_zero, map_zero]
      · let μ := YoungDiagram.ofPartition lam
        have hr : c + 1 ≤ μ.colLen 0 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlam)
        have hn : c + 1 ≤ n :=
          (hr.trans (colLen_le_card μ 0)).trans_eq (YoungDiagram.card_ofPartition lam)
        -- CP v1 Proposition 6.1, p. 25 assumes consecutive labels on
        -- adjacent column boxes. A (2,1) tableau can have column labels
        -- 1,3. The registered prefix test chooses the column-superstandard
        -- witness, for which the consecutive labels follow from reading order.
        have hsign : A (a q n (c + 1)) lam ≠ 0 := by
          intro h0
          have hρ := matrix_rho q reg n lam (a q n (c + 1))
          rw [show split q reg n (a q n (c + 1)) lam = 0 from h0, map_zero] at hρ
          have ht := hρ.symm
          change rep q reg μ ((AlgEquiv.cast (R := K) (A := H q)
            (YoungDiagram.card_ofPartition lam).symm) (a q n (c + 1))) = 0 at ht
          rw [cast_a] at ht
          exact prefix_nonzero_on_tableaux q reg μ (c + 1) hr ht
        have hz := block_identity_killed (n := n) F (A (a q n (c + 1)))
          ((hF _).trans (prefix_annihilates_words q reg (Nat.lt_succ_self c) hn)) lam hsign
        rw [← one_mul (A x lam), Pi.single_mul, map_mul, hz, zero_mul]
    rw [← hF x, ← Finset.univ_sum_single (A x), map_sum]
    exact Finset.sum_eq_zero fun lam _ => hk lam

end
end MinimalGeneration
namespace MinimalGeneration

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup
open MinimalSpectrum
open scoped TensorProduct

noncomputable section

variable {K : Type} [Field K]

abbrev TensorSpace (K : Type) [Field K] (n c : ℕ) :=
  PiTensorProduct K (fun _ : Fin n => Finsupp (Fin c) K)

abbrev colourReverse (n c : ℕ) : Equiv.Perm (Fin n → Fin c) :=
  Equiv.piCongrRight (fun _ => Fin.revPerm)

def wordToTensor (n c : ℕ) : WordSpace K n c ≃ₗ[K] TensorSpace K n c := by
  classical
  exact (Finsupp.domLCongr (colourReverse n c)).trans PiTensorProduct.ofFinsuppEquiv'.symm

abbrev tensorWord {n c : ℕ} (w : Fin n → Fin c) : TensorSpace K n c :=
  ⨂ₜ[K] i, Finsupp.single (w i) (1 : K)

private theorem reverse_single_to_tensor {n c : ℕ} (w : Fin n → Fin c) :
    wordToTensor n c (Finsupp.single (colourReverse n c w) (1 : K)) = tensorWord w := by
  classical
  unfold wordToTensor
  apply PiTensorProduct.ofFinsuppEquiv'.injective
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Finsupp.domLCongr_single,
    PiTensorProduct.ofFinsuppEquiv'_tprod_single, Finset.prod_const_one]
  congr 1
  funext j
  exact Fin.rev_rev (w j)

-- CP v1, §5, uses the correction on increasing colours. TauCeti's
-- Jimbo generator has it on decreasing colours. Pointwise Fin.rev
-- interchanges the inequalities and commutes with the strand swap.
-- This also checks the ordered pure tensors in the reviewed translation.
theorem tensor_generator (q : Kˣ) {n c : ℕ} (i : Fin (n - 1)) (w : Fin n → Fin c) :
    let L : WordSpace K n c ≃ₗ[K] TensorSpace K n c := wordToTensor n c
    let j := strand i
    let k := strandSucc i
    L.conjAlgEquiv K (jimbo (Fin c) q (T q i)) (tensorWord w) =
      if w j = w k then (q : K) • tensorWord w
      else if w j < w k then tensorWord (w ∘ Equiv.swap j k) +
        ((q : K) - (↑q⁻¹ : K)) • tensorWord w
      else tensorWord (w ∘ Equiv.swap j k) := by
  classical
  intro L j k
  let R := colourReverse n c
  have hw : L.symm (tensorWord w) = Finsupp.single (R w) (1 : K) :=
    L.symm_apply_eq.mpr (reverse_single_to_tensor w).symm
  have hswap : (R w) ∘ Equiv.swap j k = R (w ∘ Equiv.swap j k) := rfl
  have he : R w j = R w k ↔ w j = w k := Fin.revPerm.injective.eq_iff
  have hl : R w j < R w k ↔ w k < w j := Fin.rev_lt_rev
  change L (jimbo (Fin c) q (T q i) (L.symm (tensorWord w))) = _
  rw [hw, jimbo_T, KnotTheory.jimboGenerator_single_one, hswap]
  have hrest : L (Finsupp.single (R w) (1 : K)) = tensorWord w := reverse_single_to_tensor w
  by_cases h : w j = w k
  · rw [if_pos (he.mpr h), if_pos h, map_smul, hrest]
  · rw [if_neg (mt he.mp h), if_neg h]
    have hmain : L (Finsupp.single (R (w ∘ Equiv.swap j k)) (1 : K)) =
        tensorWord (w ∘ Equiv.swap j k) := reverse_single_to_tensor _
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [if_neg (mt hl.mp (not_lt_of_ge hlt.le)), if_pos hlt, map_add, map_smul, hmain, hrest]
    · rw [if_pos (hl.mpr hgt), if_neg (not_lt_of_ge hgt.le), hmain]

end
end MinimalGeneration
namespace MinimalGeneration

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup TauCeti.YoungTableau
open MinimalSpectrum
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

open private matrix_rho from FusedCentrality.MinimalKernelSpectrum

private theorem components_mul (reg : Regular q) {n : ℕ} (x y : H q n)
    (lam : Nat.Partition n) :
    split q reg n (x * y) lam = split q reg n x lam * split q reg n y lam := by
  rw [map_mul]
  rfl

private theorem matrix_eq_smul_of_on_range (reg : Regular q) {n : ℕ}
    (lam : Nat.Partition n) {e x : H q n} (hx : x * e = x) (s : K)
    (hs : ∀ v : LinearMap.range (rho q reg n lam e), rho q reg n lam x v = s • (v : _)) :
    split q reg n x lam = s • split q reg n e lam := by
  let F := rho q reg n lam
  have hv (v : Tableau n lam → K) : F x v = s • F e v := by
    have h := hs ⟨F e v, LinearMap.mem_range_self _ _⟩
    change F x (F e v) = s • F e v at h
    rwa [← mul_apply_eq_comp, ← map_mul, hx] at h
  apply (Matrix.toLinAlgEquiv' : Matrix (Tableau n lam) (Tableau n lam) K ≃ₐ[K] _).injective
  change Matrix.toLin' (split q reg n x lam) = Matrix.toLin' (s • split q reg n e lam)
  rw [map_smul, matrix_rho, matrix_rho]
  exact LinearMap.ext hv

private theorem corner_kernel_iff {H V U : Type} [Ring H] [Algebra K H]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    (σ : H →ₐ[K] Module.End K V) (L : V ≃ₗ[K] U)
    (e : H) (he : IsIdempotentElem e)
    (ρ : he.Corner →+* Module.End K (LinearMap.range ((L.conjAlgEquiv K) (σ e))))
    (hρ : ∀ (x : he.Corner) (v : LinearMap.range ((L.conjAlgEquiv K) (σ e))),
      ((ρ x) v : U) = ((L.conjAlgEquiv K) (σ x.val)) v.val)
    (x : he.Corner) :
    x ∈ TwoSidedIdeal.ker ρ ↔ σ x.val = 0 := by
  rw [TwoSidedIdeal.mem_ker]
  let π := (L.conjAlgEquiv K).toAlgHom.comp σ
  have hx := ((Subsemigroup.mem_corner_iff he).mp x.property).2
  constructor
  · intro h
    apply (L.conjAlgEquiv K).injective
    rw [map_zero]
    apply LinearMap.ext
    intro u
    let v : LinearMap.range ((L.conjAlgEquiv K) (σ e)) :=
      ⟨π e u, LinearMap.mem_range_self _ _⟩
    have hv := hρ x v
    change ((ρ x) v : U) = π x.val (π e u) at hv
    rw [h, LinearMap.zero_apply, Submodule.coe_zero, ← mul_apply_eq_comp, ← map_mul, hx] at hv
    exact hv.symm
  · intro h
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simpa [h] using hρ x v

-- The last step of Alphabeta Math Theorem 7.5, using the block identities
-- compressed by e. The inverse scalars assemble into one element of the
-- corner, so multiplying by it gives the identity on the forbidden blocks.
private theorem corner_span_eq_kernel (reg : Regular q) {n c : ℕ} {U : Type}
    [AddCommGroup U] [Module K U]
    (L : WordSpace K n c ≃ₗ[K] U) (e : H q n) (he : IsIdempotentElem e)
    (X : he.Corner)
    (ρ : he.Corner →+* Module.End K
      (LinearMap.range ((L.conjAlgEquiv K) (jimbo (Fin c) q e))))
    (hρ : ∀ (x : he.Corner) (v : LinearMap.range ((L.conjAlgEquiv K) (jimbo (Fin c) q e))),
      ((ρ x) v : U) = ((L.conjAlgEquiv K) (jimbo (Fin c) q x.val)) v.val)
    (hspectrum : ∀ lam : Nat.Partition n,
      LinearMap.range (rho q reg n lam e) ≠ ⊥ →
      ((YoungDiagram.ofPartition lam).colLen 0 ≤ c →
        ∀ v : LinearMap.range (rho q reg n lam e), rho q reg n lam X.val v = 0) ∧
      (c < (YoungDiagram.ofPartition lam).colLen 0 →
        ∃ s : K, s ≠ 0 ∧ ∀ v : LinearMap.range (rho q reg n lam e),
          rho q reg n lam X.val v = s • (v : _))) :
    TwoSidedIdeal.span ({X} : Set he.Corner) = TwoSidedIdeal.ker ρ := by
  classical
  let S := split q reg n
  let visible (lam : Nat.Partition n) := (YoungDiagram.ofPartition lam).colLen 0 ≤ c
  have hAbs (x : he.Corner) (lam : Nat.Partition n) :
      S e lam * S x.val lam = S x.val lam ∧ S x.val lam * S e lam = S x.val lam := by
    obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp x.property
    exact ⟨(components_mul q reg e x.val lam).symm.trans (congrArg (fun t => S t lam) hl),
      (components_mul q reg x.val e lam).symm.trans (congrArg (fun t => S t lam) hr)⟩
  have hRange (lam : Nat.Partition n) (h : S e lam ≠ 0) :
      LinearMap.range (rho q reg n lam e) ≠ ⊥ := by
    rw [Ne, LinearMap.range_eq_bot, ← matrix_rho]
    intro h0
    apply h
    exact (Matrix.toLinAlgEquiv' : Matrix (Tableau n lam) (Tableau n lam) K ≃ₐ[K] _).injective
      (h0.trans (map_zero (Matrix.toLinAlgEquiv' :
        Matrix (Tableau n lam) (Tableau n lam) K ≃ₐ[K] _)).symm)
  have hCutoff (x : he.Corner) : x ∈ TwoSidedIdeal.ker ρ ↔
      ∀ lam, visible lam → S x.val lam = 0 :=
    (corner_kernel_iff (jimbo (Fin c) q) L e he ρ hρ x).trans (jimbo_eq_zero_iff q reg x.val)
  apply le_antisymm
  · apply TwoSidedIdeal.span_le.mpr
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    apply (hCutoff X).mpr
    intro lam hAllowed
    by_cases he0 : S e lam = 0
    · simpa [he0] using (hAbs X lam).2.symm
    · have hs := (hspectrum lam (hRange lam he0)).1 hAllowed
      have hv : ∀ v : LinearMap.range (rho q reg n lam e),
          rho q reg n lam X.val v = (0 : K) • (v : _) := by
        intro v
        rw [hs, zero_smul]
      simpa only [zero_smul] using
        matrix_eq_smul_of_on_range q reg lam ((Subsemigroup.mem_corner_iff he).mp X.property).2 0 hv
  · intro x hx
    have hscalar (lam : Nat.Partition n) : ∃ s : K, s ≠ 0 ∧
        (¬ visible lam → S X.val lam = s • S e lam) := by
      by_cases he0 : S e lam = 0
      · refine ⟨1, one_ne_zero, fun _ => ?_⟩
        simpa [he0] using (hAbs X lam).2.symm
      · by_cases hvis : visible lam
        · exact ⟨1, one_ne_zero, fun h => (h hvis).elim⟩
        · obtain ⟨s, hs, hv⟩ := (hspectrum lam (hRange lam he0)).2 (lt_of_not_ge hvis)
          exact ⟨s, hs, fun _ => matrix_eq_smul_of_on_range q reg lam
            ((Subsemigroup.mem_corner_iff he).mp X.property).2 s hv⟩
    choose scalar hscalar_ne hscalar_eq using hscalar
    let z := S.symm (fun lam => (scalar lam)⁻¹ • (1 : Matrix (Tableau n lam) (Tableau n lam) K))
    let b : he.Corner := ⟨e * z * e, ⟨z, rfl⟩⟩
    have hprod : x * X * b = x := by
      apply Subtype.ext
      apply S.injective
      funext lam
      change S (x.val * X.val * (e * z * e)) lam = S x.val lam
      rw [components_mul, components_mul, components_mul, components_mul]
      by_cases hvis : visible lam
      · rw [(hCutoff x).mp hx lam hvis, zero_mul, zero_mul]
      · have hz : S z lam = (scalar lam)⁻¹ •
            (1 : Matrix (Tableau n lam) (Tableau n lam) K) :=
          congrFun (S.apply_symm_apply _) lam
        have heE : S e lam * S e lam = S e lam :=
          (components_mul q reg e e lam).symm.trans (congrArg (fun t => S t lam) he.eq)
        have hb : (S e lam * S z lam) * S e lam = (scalar lam)⁻¹ • S e lam := by
          rw [hz, Matrix.mul_smul, mul_one, Matrix.smul_mul, heE]
        have hleft : S x.val lam * S X.val lam = scalar lam • S x.val lam := by
          rw [hscalar_eq lam hvis, Matrix.mul_smul, (hAbs x lam).2]
        change (S x.val lam * S X.val lam) * ((S e lam * S z lam) * S e lam) = S x.val lam
        rw [hleft, hb, Matrix.smul_mul, Matrix.mul_smul, (hAbs x lam).2,
          smul_smul, mul_inv_cancel₀ (hscalar_ne lam), one_smul]
    let I := TwoSidedIdeal.span ({X} : Set he.Corner)
    have hX : X ∈ I := TwoSidedIdeal.subset_span (Set.mem_singleton X)
    rw [← hprod]
    exact I.mul_mem_right _ _ (I.mul_mem_left x X hX)

end
end MinimalGeneration
namespace MinimalGeneration

open TauCeti.TypeAHeckeAlgebra MinimalSpectrum
noncomputable section

private theorem complexRegularity (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1) : Regular q := by
  intro d hd
  rcases hq with h | h
  · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
  · intro hz
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact h d hd (sub_eq_zero.mp hmul.symm)
private theorem ratFuncRegularity :
    Regular (Units.mk0 (RatFunc.X : RatFunc Complex) RatFunc.X_ne_zero) := by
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
  omega
end
end MinimalGeneration

theorem MinimalKernelGeneration : (
let cornerAction :=
  fun (K H U : Type) [Field K] [Ring H] [Algebra K H] [AddCommGroup U] [Module K U]
      (π : H →ₐ[K] Module.End K U) (e : H) (he : IsIdempotentElem e) =>
    let A := IsIdempotentElem.Corner he
    let V := LinearMap.range (π e)
    show A →+* Module.End K ↥V from by
      let preserves (x : A) : ∀ v ∈ V, π (Subtype.val x) v ∈ V := by
        intro v _
        have hx := ((Subsemigroup.mem_corner_iff he).mp (Subtype.property x)).1
        refine ⟨π (Subtype.val x) v, ?_⟩
        change π e (π (Subtype.val x) v) = _
        rw [← mul_apply_eq_comp, ← map_mul, hx]
      let act (x : A) : Module.End K ↥V :=
        LinearMap.restrict (π (Subtype.val x)) (preserves x)
      refine { toFun := act, map_zero' := ?zero, map_one' := ?one,
               map_add' := ?add, map_mul' := ?mul }
      case zero =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π 0 (Subtype.val v) = 0
        simp only [map_zero, LinearMap.zero_apply]
      case one =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π e (Subtype.val v) = Subtype.val v
        obtain ⟨w, hw⟩ := (LinearMap.mem_range.mp (Subtype.property v))
        rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
      case add =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x + Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (Subtype.val v) + π (Subtype.val y) (Subtype.val v)
        simp only [map_add, LinearMap.add_apply]
      case mul =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x * Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (π (Subtype.val y) (Subtype.val v))
        rw [map_mul, mul_apply_eq_comp]
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (hN : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
      let cs := TauCeti.permCoxeterSystem m
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun n => ((q : K) ^ 2) ^ n)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      let hQP : IsUnit QP := by
        apply isUnit_iff_ne_zero.mpr
        dsimp only [QP]
        refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
        simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
          regular (j + 1) (Nat.succ_pos j)
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H m := (↑((IsUnit.unit hQP)⁻¹) : K) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
            TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
      let prefixIndices : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units (H m) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let he : IsIdempotentElem e := by
        obtain ⟨he, _⟩ :=
          (ParabolicSymmetrizer K q N (Nat.le_trans hN (Nat.le_succ N)) k hk hQP).2.2
        exact he
      let A := IsIdempotentElem.Corner he
      let middle : H m := (↑Gamma : H m) * a * (↑(Gamma⁻¹) : H m)
      let X : A := ⟨e * middle * e, ⟨middle, rfl⟩⟩
      let U := PiTensorProduct K (fun _ : Fin m => Finsupp (Fin N) K)
      let tensorBasis : U ≃ₗ[K] Finsupp (Fin m → Fin N) K := by
        classical
        exact PiTensorProduct.ofFinsuppEquiv'
      let colourRev : Equiv.Perm (Fin m → Fin N) :=
        Equiv.piCongrRight (fun _ : Fin m => (Fin.revPerm : Equiv.Perm (Fin N)))
      let reverseWords : Finsupp (Fin m → Fin N) K ≃ₗ[K] Finsupp (Fin m → Fin N) K :=
        Finsupp.domLCongr colourRev
      let wordToTensor := LinearEquiv.trans reverseWords (LinearEquiv.symm tensorBasis)
      let π : H m →ₐ[K] Module.End K U :=
        AlgHom.comp (AlgEquiv.toAlgHom (LinearEquiv.conjAlgEquiv K wordToTensor))
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q (n := m))
      let ρ := cornerAction K (H m) U π e he
      TwoSidedIdeal.span ({X} : Set A) = TwoSidedIdeal.ker ρ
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
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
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
  classical
  -- The reviewed tensor representation is the actual Jimbo action conjugated
  -- by colour reversal and the tensor-basis equivalence. The corner action
  -- restricts it to the range of the actual parabolic symmetrizer.
  intro cornerAction endpoint
  constructor <;>
    first
    | intro q hq
      let reg := MinimalGeneration.complexRegularity q hq
      have hSpectrum := MinimalKernelSpectrum.1 q hq
    | let q := Units.mk0 (RatFunc.X : RatFunc Complex) RatFunc.X_ne_zero
      let reg := MinimalGeneration.ratFuncRegularity
      have hSpectrum := MinimalKernelSpectrum.2
  all_goals
    intro N hN r k hk m H cs qInteger QP hQP coordinates P e prefixIndices a b word Gamma
      he A middle X U tensorBasis colourRev reverseWords wordToTensor π ρ
    refine MinimalGeneration.corner_span_eq_kernel q reg (MinimalGeneration.wordToTensor m N) e he X ρ
      (fun _ _ => rfl) ?_
    intro lam hRange
    have hX : X.val = e * (↑Gamma : H m) * a * (↑(Gamma⁻¹) : H m) * e := by
      change e * middle * e = _
      simp only [middle, mul_assoc]
    -- The displayed generator is the same sandwich as in Proposition 7.4.
    -- Its scalar computation includes both the case of the empty tail and
    -- all original specializations. No order on the composition is used.
    obtain ⟨hle, hlt, heq⟩ := hSpectrum N hN k hk lam hRange
    rw [hX]
    constructor
    · intro h
      exact hlt (show (YoungDiagram.ofPartition lam).colLen 0 < r from by
        dsimp only [r]
        omega)
    · intro h
      obtain ⟨nu, _, hs, hv⟩ := heq (by omega)
      exact ⟨_, hs, hv⟩)
