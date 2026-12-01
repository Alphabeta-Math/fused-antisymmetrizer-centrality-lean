import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.FirstColumnSignRestriction
import FusedCentrality.SignSchurNormalization
import FusedCentrality.ExactParabolicCompression
import FusedCentrality.SplitSymmetricTraceWeights
import FusedCentrality.ParabolicSymmetrizer

set_option maxHeartbeats 2000000

namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

abbrev Regular := ∀ d : ℕ, 0 < d → additiveContent ((q : K)^2) (d : Int) ≠ 0
abbrev H (n : ℕ) := TypeAHeckeAlgebra K q n
abbrev W (n : ℕ) := Equiv.Perm (Fin n)
abbrev sgn : K := -(↑q⁻¹ : K)
abbrev prefixSet (n r : ℕ) : Set (Fin (n - 1)) := {i | i.val + 1 < r}
abbrev a (n r : ℕ) : H q n :=
  parabolicEigenSum (permCoxeterSystem n) (prefixSet n r) (sgn q)
abbrev p (r : ℕ) : K :=
  ∑ w : W r, (↑q⁻¹ : K) ^ (2 * (permCoxeterSystem r).length w)
abbrev rep (reg : Regular q) (μ : YoungDiagram) :=
  seminormalRep q μ (fun d hd _ => reg d hd)
abbrev Tableau (n : ℕ) (lam : Nat.Partition n) :=
  StandardYoungTableau (YoungDiagram.ofPartition lam)
abbrev row (n : ℕ) (lam : Nat.Partition n) : Tableau n lam :=
  StandardYoungTableau.rowSuperstandard _
abbrev split (reg : Regular q) (n : ℕ) :=
  seminormalPiEquiv (n := n) (q := q) (fun d hd _ => reg d hd)
abbrev primitive (reg : Regular q) (n : ℕ) (lam : Nat.Partition n) : H q n :=
  (split q reg n).symm (Pi.single lam (Matrix.single (row n lam) (row n lam) (1 : K)))
abbrev schur (reg : Regular q) (n : ℕ) (lam : Nat.Partition n) : K :=
  (canonicalTrace (q := q) (permCoxeterSystem n) (primitive q reg n lam))⁻¹
abbrev rho (reg : Regular q) (n : ℕ) (lam : Nat.Partition n) :
    H q n →ₐ[K] Module.End K (Tableau n lam → K) :=
  (rep q reg (YoungDiagram.ofPartition lam)).comp
    (AlgEquiv.cast (R := K) (A := H q) (YoungDiagram.card_ofPartition lam).symm).toAlgHom


private theorem matrix_rho (reg : Regular q) (n : ℕ) (lam : Nat.Partition n) (x : H q n) :
    Matrix.toLin' (split q reg n x lam) = rho q reg n lam x := by
  rw [seminormalPiEquiv_apply]
  apply Matrix.toLin'_toMatrix'

private theorem comp_generators {n : ℕ} {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module K U] [Module K V]
    (σ : H q n →ₐ[K] Module.End K U) (τ : H q n →ₐ[K] Module.End K V)
    (f : U →ₗ[K] V)
    (h : ∀ i u, τ (T q i) (f u) = f (σ (T q i) u))
    (x : H q n) (u : U) : τ x (f u) = f (σ x u) := by
  have hx : x ∈ Algebra.adjoin K (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  revert u
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h i
  | algebraMap c => intro u; simp
  | add y z _ _ hy hz => intro u; simp [hy, hz]
  | mul y z _ _ hy hz =>
    intro u
    simp only [map_mul, mul_apply_eq_comp, hz, hy]

private theorem range_rank_one {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (Matrix.single t t (1 : K)))) = 1 := by
  suffices hrange : LinearMap.range (Matrix.toLin' (Matrix.single t t (1 : K))) =
      K ∙ (Pi.single t (1 : K)) by
    rw [hrange]
    apply finrank_span_singleton
    intro h
    have := congrFun h t
    simpa using this
  have heval (v : ι → K) :
      Matrix.toLin' (Matrix.single t t (1 : K)) v = v t • Pi.single t 1 := by
    rw [Matrix.toLin'_apply]
    ext i
    by_cases hi : i = t
    · subst i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single t]
      · simp
      · intro j _ hj
        simp [Matrix.single_apply, Ne.symm hj]
      · simp
    · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Ne.symm hi]
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    rw [heval]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨Pi.single t c, by rw [heval]; simp⟩

private theorem rank_on_range {V U : Type} [AddCommGroup V] [AddCommGroup U]
    [Module K V] [Module K U] (P A : Module.End K V) (B : Module.End K U)
    (f : U ≃ₗ[K] LinearMap.range P)
    (hf : ∀ u, A (f u : V) = (f (B u) : V)) :
    Module.finrank K (LinearMap.range (A * P)) = Module.finrank K (LinearMap.range B) := by
  let F : U →ₗ[K] V := (LinearMap.range P).subtype.comp f.toLinearMap
  have hF : Function.Injective F := Subtype.val_injective.comp f.injective
  have hRange : LinearMap.range (A * P) = (LinearMap.range B).map F := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      let u := f.symm ⟨P w, ⟨w, rfl⟩⟩
      have hu : (f u : V) = P w := congrArg Subtype.val (f.apply_symm_apply _)
      exact ⟨B u, ⟨u, rfl⟩, by change (f (B u) : V) = A (P w); rw [← hf, hu]⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨w, hw⟩ := (f u).property
      exact ⟨w, by change A (P w) = (f (B u) : V); rw [hw, hf]⟩
  rw [hRange]
  exact (Submodule.equivMapOfInjective F hF _).finrank_eq.symm

end
end MinimalSpectrum

namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup
open Finsupp
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)
variable {n c : ℕ}

abbrev WordSpace (K : Type) [Field K] (n c : ℕ) := (Fin n → Fin c) →₀ K
abbrev word (f : Fin n → Fin c) (d : W n) : Fin n → Fin c := f ∘ d.symm
abbrev generatorSet (f : Fin n → Fin c) : Set (Fin (n - 1)) :=
  {i | f (strand i) = f (strandSucc i)}
abbrev minima (f : Fin n → Fin c) :=
  {d : W n // (permCoxeterSystem n).IsMinimalCosetRep (generatorSet f) d}
abbrev wordIdeal (f : Fin n → Fin c) := permutationModule (q := q)
  (permCoxeterSystem n) (generatorSet f)

private theorem word_mul_simple_left (f : Fin n → Fin c) (d : W n) (i : Fin (n - 1)) :
    word f ((permCoxeterSystem n).simple i * d) =
      word f d ∘ Equiv.swap (strand i) (strandSucc i) := by
  rw [permCoxeterSystem_simple, transposition_eq_swap]
  rfl

-- Equality of the two words gives membership in the fibre subgroup directly;
-- minimum-coset uniqueness then avoids passing through the general table classification.
private theorem word_injective (f : Fin n → Fin c)
    (hJ : (permCoxeterSystem n).parabolic (generatorSet f) = fiberSubgroup f) :
    Function.Injective (fun d : minima f => word f d.val) := by
  intro d e h
  apply Subtype.ext
  apply CoxeterSystem.IsMinimalCosetRep.eq_of_inv_mul_mem (permCoxeterSystem n) d.property e.property
  rw [hJ, mem_fiberSubgroup]
  intro x
  change f (d.val.symm (e.val x)) = f x
  simpa only [word, Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (e.val x)

private theorem word_mul_right (f : Fin n → Fin c) (d h : W n)
    (hh : h ∈ fiberSubgroup f) : word f (d * h) = word f d := by
  change (f ∘ h.symm) ∘ d.symm = f ∘ d.symm
  rw [comp_symm_eq_self_iff_mem_fiberSubgroup.mpr hh]

private theorem swap_word_eq {w : Fin n → Fin c} {x y : Fin n} (h : w x = w y) :
    w ∘ Equiv.swap x y = w :=
  comp_eq_self_iff_mem_fiberSubgroup.mpr (swap_mem_fiberSubgroup h)

private theorem min_mul_simple_iff (f : Fin n → Fin c)
    (hJ : (permCoxeterSystem n).parabolic (generatorSet f) = fiberSubgroup f)
    (d : minima f) (i : Fin (n - 1)) :
    (permCoxeterSystem n).IsMinimalCosetRep (generatorSet f)
      ((permCoxeterSystem n).simple i * d.val) ↔
        word f d.val (strand i) ≠ word f d.val (strandSucc i) := by
  let cs := permCoxeterSystem n
  constructor
  · intro hm heq
    have hw := (word_mul_simple_left f d.val i).trans (swap_word_eq heq)
    have h := congrArg Subtype.val
      (word_injective f hJ (a₁ := ⟨cs.simple i * d.val, hm⟩) (a₂ := d) hw)
    exact cs.simple_ne_one i (mul_right_cancel (h.trans (one_mul d.val).symm))
  · intro hne
    rcases d.property.simple_mul_or_exists_eq_mul_simple cs i with h | ⟨j, hj, heq⟩
    · exact h
    exfalso
    apply hne
    have hj' : cs.simple j ∈ fiberSubgroup f := hJ ▸ cs.simple_mem_parabolic hj
    have hw := (word_mul_simple_left f d.val i).symm.trans
      ((congrArg (word f) heq).trans (word_mul_right f d.val (cs.simple j) hj'))
    have := congrFun hw (strandSucc i)
    simpa using this

/-- The actual minimum-coset basis, sent to the actual word vectors. -/
def wordMap (f : Fin n → Fin c) : wordIdeal q f →ₗ[K] WordSpace K n c :=
  (permutationModuleBasis (q := q) (permCoxeterSystem n) (generatorSet f)).constr K
    (fun d => single (word f d.val) (1 : K))

theorem wordMap_injective (f : Fin n → Fin c)
    (hJ : (permCoxeterSystem n).parabolic (generatorSet f) = fiberSubgroup f) :
    Function.Injective (wordMap q f) :=
  Module.Basis.injective_constr_of_linearIndependent _
    ((Finsupp.linearIndependent_single_one K (Fin n → Fin c)).comp _ (word_injective f hJ))

-- Alphabeta Math's parabolic-minimum argument, step 1.2, and length
-- multiplication, steps 2.1 and 3.1. The reviewed composition is unordered.
-- Use the general parabolic basis and the three Jimbo generator cases; the
-- partition-indexed Young permutation-module API would not cover this f.
theorem wordMap_intertwines (f : Fin n → Fin c)
    (hJ : (permCoxeterSystem n).parabolic (generatorSet f) = fiberSubgroup f)
    (hf : Monotone f) (x : H q n) (v : wordIdeal q f) :
    jimbo (Fin c) q x (wordMap q f v) = wordMap q f (x • v) := by
  classical
  let cs := permCoxeterSystem n
  let J := generatorSet f
  let B := permutationModuleBasis (q := q) cs J
  let F := wordMap q f
  let σ : H q n →ₐ[K] Module.End K (wordIdeal q f) :=
    Algebra.lsmul K K (wordIdeal q f)
  apply comp_generators q σ (jimbo (Fin c) q) F
  intro i v
  suffices h : (jimbo (Fin c) q (T q i)).comp F = F.comp (σ (T q i)) from
    LinearMap.congr_fun h v
  apply B.ext
  intro d
  have hF (e : minima f) : F (B e) = single (word f e.val) (1 : K) :=
    Module.Basis.constr_basis _ _ _ e
  change jimbo (Fin c) q (T q i) (F (B d)) = F (T q i • B d)
  rw [hF, jimbo_T, KnotTheory.jimboGenerator_single_one]
  by_cases he : word f d.val (strand i) = word f d.val (strandSucc i)
  · rw [if_pos he, T_smul_permutationModuleBasis_of_not_minimal cs J d i
      (fun hm => (min_mul_simple_iff f hJ d i).mp hm he), map_smul, hF]
  · have hm := (min_mul_simple_iff f hJ d i).mpr he
    rw [if_neg he, ← word_mul_simple_left f d.val i]
    by_cases hd : cs.IsLeftDescent d.val i
    · have hp := isLeftDescent_permCoxeterSystem_iff.mp hd
      have hle := hf hp.le
      have hlt : word f d.val (strandSucc i) < word f d.val (strand i) :=
        lt_of_le_of_ne hle (Ne.symm he)
      rw [if_neg (not_lt_of_ge hlt.le),
        T_smul_permutationModuleBasis_of_descent cs J d i hd, map_add, map_smul, hF, hF]
      exact add_comm _ _
    · have hp : d.val.symm (strand i) ≤ d.val.symm (strandSucc i) :=
        le_of_not_gt (fun hg => hd (isLeftDescent_permCoxeterSystem_iff.mpr hg))
      have hlt : word f d.val (strand i) < word f d.val (strandSucc i) :=
        lt_of_le_of_ne (hf hp) he
      rw [if_pos hlt, T_smul_permutationModuleBasis_of_ascent cs J d i hd hm, hF]

/-- The word orbit consists of the translates of the initial colour word. -/
theorem range_wordMap (f : Fin n → Fin c)
    (hJ : (permCoxeterSystem n).parabolic (generatorSet f) = fiberSubgroup f) :
    LinearMap.range (wordMap q f) =
      Submodule.span K (Set.range fun d : W n => single (word f d) (1 : K)) := by
  classical
  let cs := permCoxeterSystem n
  let J := generatorSet f
  let B := permutationModuleBasis (q := q) cs J
  have hF (e : minima f) :
      wordMap q f (B e) = single (word f e.val) (1 : K) :=
    Module.Basis.constr_basis _ _ _ e
  change (wordMap q f).range = _
  rw [← Submodule.map_top, ← B.span_eq, Submodule.map_span]
  rw [← Set.range_comp]
  simp only [Function.comp_def, hF]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨d, rfl⟩
    exact ⟨d.val, rfl⟩
  · rintro _ ⟨d, rfl⟩
    obtain ⟨⟨x, y⟩, h⟩ := (cs.minimalCosetRepProdParabolicEquiv J).surjective d
    rw [CoxeterSystem.minimalCosetRepProdParabolicEquiv_apply] at h
    exact ⟨x, congrArg (fun w => single w (1 : K))
      ((word_mul_right f x.val y.val (hJ ▸ y.property)).symm.trans (congrArg (word f) h))⟩

end
end MinimalSpectrum

namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup Finsupp
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

private theorem sign_quadratic :
    sgn q * sgn q = ((q : K) - (↑q⁻¹ : K)) * sgn q + 1 := by
  have h : (q : K) * (↑q⁻¹ : K) = 1 := by simp
  dsimp only [sgn]
  linear_combination h

private theorem q_sub_sign_ne (reg : Regular q) : (q : K) - sgn q ≠ 0 := by
  intro h
  have hq : (q : K) * (↑q⁻¹ : K) = 1 := by simp
  have hsum : (q : K)^2 + 1 = 0 := by
    dsimp only [sgn] at h
    linear_combination (q : K) * h - hq
  apply reg 2 (by decide)
  rw [additiveContent_natCast]
  simpa [Finset.sum_range_succ, add_comm] using hsum

private theorem sign_mul_generator {n r : ℕ} {i : Fin (n - 1)} (hi : i ∈ prefixSet n r) :
    a q n r * T q i = sgn q • a q n r :=
  parabolicEigenSum_mul_T (permCoxeterSystem n) (prefixSet n r) (sign_quadratic q) hi

private theorem sign_kills_adjacent {n r c : ℕ} (reg : Regular q) {i : Fin (n - 1)}
    (hi : i ∈ prefixSet n r) (w : Fin n → Fin c) (hw : w (strand i) = w (strandSucc i)) :
    jimbo (Fin c) q (a q n r) (single w (1 : K)) = 0 := by
  let J := jimbo (n := n) (Fin c) q
  let v := single w (1 : K)
  have hg : J (T q i) v = (q : K) • v := by
    rw [jimbo_T, KnotTheory.jimboGenerator_single_one, if_pos hw]
  have h := congrArg (fun t : H q n => J t v) (sign_mul_generator q hi)
  change J (a q n r * T q i) v = J (sgn q • a q n r) v at h
  rw [map_mul, mul_apply_eq_comp, hg] at h
  simp only [map_smul, LinearMap.smul_apply] at h
  have hz : ((q : K) - sgn q) • J (a q n r) v = 0 := by
    rwa [sub_smul, sub_eq_zero]
  exact (smul_eq_zero.mp hz).resolve_left (q_sub_sign_ne q reg)

private theorem sign_kills_of_swap {n r c : ℕ} {i : Fin (n - 1)}
    (hi : i ∈ prefixSet n r) (w : Fin n → Fin c)
    (h : jimbo (Fin c) q (a q n r)
      (single (w ∘ Equiv.swap (strand i) (strandSucc i)) (1 : K)) = 0) :
    jimbo (Fin c) q (a q n r) (single w (1 : K)) = 0 := by
  let J := jimbo (n := n) (Fin c) q
  let t := Equiv.swap (strand i) (strandSucc i)
  let u := w ∘ t
  have hu : u ∘ t = w := by
    funext x
    simp [u, t]
  change J (a q n r) (single u (1 : K)) = 0 at h
  by_cases he : w (strand i) = w (strandSucc i)
  · have hsame : u = w := swap_word_eq he
    rwa [hsame] at h
  have he' : u (strand i) ≠ u (strandSucc i) := by
    simpa [u, t] using Ne.symm he
  have hz : J (a q n r) (J (T q i) (single u (1 : K))) = 0 := by
    rw [← mul_apply_eq_comp, ← map_mul, sign_mul_generator q hi, map_smul, LinearMap.smul_apply, h,
      smul_zero]
  rw [jimbo_T, KnotTheory.jimboGenerator_single_one, if_neg he', show
    u ∘ Equiv.swap (strand i) (strandSucc i) = w from hu] at hz
  split_ifs at hz with hl
  · exact hz
  · simpa only [map_add, map_smul, h, smul_zero, add_zero] using hz

-- For a repeated prefix colour, move its second occurrence towards its first.
-- The Jimbo equal, increasing and decreasing cases justify each step. This
-- argument keeps all suffix positions fixed, including at the length cutoff.
private theorem sign_kills_of_repeat {n r c : ℕ} (reg : Regular q)
    (w : Fin n → Fin c) (x y : Fin n) (hxy : x < y) (hyr : y.val < r) (hw : w x = w y) :
    jimbo (Fin c) q (a q n r) (single w (1 : K)) = 0 := by
  induction hdist : y.val - x.val using Nat.strong_induction_on generalizing w x y with
  | ind d ih =>
    have hxv : x.val < y.val := hxy
    have hyv := y.isLt
    let i : Fin (n - 1) := ⟨y.val - 1, by omega⟩
    have hiy : strandSucc i = y := by
      apply Fin.ext
      simp only [val_strandSucc, i]
      omega
    have hip : i ∈ prefixSet n r := by
      change i.val + 1 < r
      simpa only [← val_strandSucc, hiy] using hyr
    by_cases hnext : x = strand i
    · exact sign_kills_adjacent q reg hip w (by simpa only [hnext, hiy] using hw)
    · have hlt : x < strand i := by
        apply Fin.lt_def.mpr
        have hval : x.val ≠ (strand i).val := fun h => hnext (Fin.ext h)
        simp only [val_strand, i] at hval ⊢
        omega
      have hneq : x ≠ y := ne_of_lt hxy
      let u := w ∘ Equiv.swap (strand i) (strandSucc i)
      apply sign_kills_of_swap q hip w
      apply ih ((strand i).val - x.val)
      · simp only [val_strand, i]
        omega
      · exact hlt
      · simp only [val_strand, i]
        omega
      · change w (Equiv.swap (strand i) (strandSucc i) x) =
            w (Equiv.swap (strand i) (strandSucc i) (strand i))
        rw [Equiv.swap_apply_of_ne_of_ne hnext (fun h => hneq (h.trans hiy)),
          Equiv.swap_apply_left, hiy]
        exact hw
      · rfl

/-- A sign sum on more prefix strands than colours kills the actual Jimbo
word action. The total number of strands can exceed the prefix length. -/
theorem prefix_annihilates_words {n r c : ℕ} (reg : Regular q)
    (hcn : c < r) (hr : r ≤ n) : jimbo (Fin c) q (a q n r) = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro w b
  have hb : single w b = b • single w (1 : K) := by simp
  rw [hb, map_smul, LinearMap.zero_apply]
  suffices h : jimbo (Fin c) q (a q n r) (single w (1 : K)) = 0 by rw [h, smul_zero]
  let f : Fin r → Fin c := fun j => w (Fin.castLE hr j)
  have hfi : ¬ Function.Injective f := by
    intro hf
    have h := Fintype.card_le_of_injective _ hf
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨x, y, hEq, hne⟩ := Function.not_injective_iff.mp hfi
  have hkill (x y : Fin r) (hxy : x < y) (hEq : f x = f y) :=
    sign_kills_of_repeat q reg w (Fin.castLE hr x) (Fin.castLE hr y) hxy y.isLt hEq
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact hkill x y hxy hEq
  · exact hkill y x hyx hEq.symm

end
end MinimalSpectrum

namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)
-- Use the checked prefix-inclusion lemma and the split trace weight calculation.
open private castAdd_sign_sum schur_ne_zero from FusedCentrality.SignSchurNormalization
open private normalizer_ne_zero from FusedCentrality.FirstColumnSignRestriction

abbrev epsilon (r : ℕ) := TauCeti.Nat.Partition.ones r
abbrev aR (r : ℕ) : H q r :=
  ∑ w : W r, sgn q ^ (permCoxeterSystem r).length w • Tw q (permCoxeterSystem r) w
abbrev zSign (reg : Regular q) (r : ℕ) : H q r :=
  (split q reg r).symm (Pi.single (epsilon r) 1)
abbrev signEnd (reg : Regular q) (mu : YoungDiagram) (r : ℕ) :=
  rep q reg mu ((p q r)⁻¹ • a q mu.card r)
abbrev test (reg : Regular q) (r s : ℕ) (nu : Nat.Partition s) : H q (r+s) :=
  castAdd K q r s (primitive q reg r (epsilon r)) * natAdd K q r s (primitive q reg s nu)
abbrev rankTest (reg : Regular q) (r s : ℕ) (lam : Nat.Partition (r+s)) (nu : Nat.Partition s) :=
  Module.finrank K (LinearMap.range (rho q reg (r+s) lam (test q reg r s nu)))
abbrev Z (r s : ℕ) : H q (r+s) :=
  let cs := permCoxeterSystem (r+s)
  let minimum := cs.IsMinimalCosetRep (blockParabolicSet r s)
  letI := Classical.decPred minimum
  Finset.sum (Finset.univ.filter minimum)
    (fun d => Tw q cs d * a q (r+s) r * Tw q cs d⁻¹)

-- Section 7.2, Eq. (12). The primitive sign test is the central sign
-- idempotent because the column tableau set has exactly one element.
private theorem castAdd_primitive_sign (reg : Regular q) (r s : ℕ)
    (hSign : aR q r = p q r • zSign q reg r) :
    castAdd K q r s (primitive q reg r (epsilon r)) =
      (p q r)⁻¹ • a q (r+s) r := by
  classical
  letI : Subsingleton (Tableau r (epsilon r)) :=
    StandardYoungTableau.subsingleton_of_rowLen_le_one
      (YoungDiagram.rowLen_ofPartition_ones_le_one r 0)
  have hmat : Matrix.single (row r (epsilon r)) (row r (epsilon r)) (1 : K) = 1 := by
    ext i j
    have h₁ : i = row r (epsilon r) := Subsingleton.elim _ _
    have h₂ : j = row r (epsilon r) := Subsingleton.elim _ _
    rw [h₁, h₂]
    simp
  have heq : primitive q reg r (epsilon r) = zSign q reg r := by
    unfold primitive zSign
    rw [hmat]
  have hCast : castAdd K q r s (aR q r) = a q (r+s) r :=
    castAdd_sign_sum q r s
  rw [hSign, map_smul] at hCast
  rw [heq, ← hCast, smul_smul, inv_mul_cancel₀ (normalizer_ne_zero q reg r), one_smul]

private theorem cast_a {n n' : ℕ} (h : n = n') (r : ℕ) :
    AlgEquiv.cast (R := K) (A := H q) h (a q n r) = a q n' r := by
  subst n'
  rfl

private theorem prefix_test_end (reg : Regular q) (r s : ℕ)
    (hSign : aR q r = p q r • zSign q reg r) (lam : Nat.Partition (r+s)) :
    rho q reg (r+s) lam (castAdd K q r s (primitive q reg r (epsilon r))) =
      signEnd q reg (YoungDiagram.ofPartition lam) r := by
  rw [castAdd_primitive_sign q reg r s hSign]
  change rep q reg _ ((AlgEquiv.cast (R := K) (A := H q) (YoungDiagram.card_ofPartition lam).symm)
    ((p q r)⁻¹ • a q (r+s) r)) = _
  rw [map_smul, cast_a]

-- For the cut with zero trailing strands, the same intertwining proof uses
-- algebraMap and never asks for a nonexistent tail generator.
private theorem spectator_intertwines (reg : Regular q) (r s : ℕ)
    (lam : Nat.Partition (r+s)) (nu : Nat.Partition s)
    (F : (Tableau s nu → K) →ₗ[K] (Tableau (r+s) lam → K))
    (hf : ∀ (j : Fin ((YoungDiagram.ofPartition nu).card - 1)) u,
      rep q reg (YoungDiagram.ofPartition lam)
        (T q ⟨r + j.val, by
          have hj := j.isLt
          have := YoungDiagram.card_ofPartition nu
          have := YoungDiagram.card_ofPartition lam
          omega⟩) (F u) = F (rep q reg (YoungDiagram.ofPartition nu) (T q j) u))
    (x : H q s) (u : Tableau s nu → K) :
    rho q reg (r+s) lam (natAdd K q r s x) (F u) = F (rho q reg s nu x u) := by
  apply comp_generators q (rho q reg s nu) ((rho q reg (r+s) lam).comp (natAdd K q r s)) F
  intro i v
  change rep q reg _ ((AlgEquiv.cast (R := K) (A := H q) (YoungDiagram.card_ofPartition lam).symm)
    (natAdd K q r s (T q i))) (F v) =
    F (rep q reg _ ((AlgEquiv.cast (R := K) (A := H q) (YoungDiagram.card_ofPartition nu).symm)
      (T q i)) v)
  rw [natAdd_T, cast_T, cast_T]
  let j : Fin ((YoungDiagram.ofPartition nu).card - 1) := Fin.cast (by
    rw [YoungDiagram.card_ofPartition]) i
  have hh := hf j v
  exact hh

private theorem primitive_rank (reg : Regular q) (s : ℕ) (nu0 nu : Nat.Partition s) :
    Module.finrank K (LinearMap.range (rho q reg s nu0 (primitive q reg s nu))) =
      if nu = nu0 then 1 else 0 := by
  classical
  rw [← matrix_rho q reg s nu0]
  change Module.finrank K (LinearMap.range (Matrix.toLin' ((split q reg s)
      ((split q reg s).symm (Pi.single nu (Matrix.single (row s nu) (row s nu) (1 : K)))) nu0))) = _
  rw [AlgEquiv.apply_symm_apply]
  by_cases h : nu = nu0
  · subst nu
    rw [Pi.single_eq_same, if_pos rfl]
    exact range_rank_one (K := K) (row s nu0)
  · rw [Pi.single_eq_of_ne (Ne.symm h), if_neg h, map_zero, LinearMap.range_zero, finrank_bot]

-- Proposition 7.4 invokes Lemma 7.3 on exactly the primitive tests used by
-- SignSchurNormalization. Move the tail factor to the left to act on the
-- image of the prefix projector, then transport its rank through f.
private theorem rankTest_eq (reg : Regular q) (r s : ℕ)
    (hSign : aR q r = p q r • zSign q reg r) (lam : Nat.Partition (r+s))
    (nu0 : Nat.Partition s)
    (f : (Tableau s nu0 → K) ≃ₗ[K] LinearMap.range
      (signEnd q reg (YoungDiagram.ofPartition lam) r))
    (hf : ∀ (j : Fin ((YoungDiagram.ofPartition nu0).card - 1)) u,
      rep q reg (YoungDiagram.ofPartition lam)
        (T q ⟨r + j.val, by
          have hj := j.isLt
          have := YoungDiagram.card_ofPartition nu0
          have := YoungDiagram.card_ofPartition lam
          omega⟩) (f u : Tableau (r+s) lam → K) =
        (f (rep q reg (YoungDiagram.ofPartition nu0) (T q j) u) : Tableau (r+s) lam → K))
    (nu : Nat.Partition s) :
    rankTest q reg r s lam nu = if nu = nu0 then 1 else 0 := by
  classical
  let F := (LinearMap.range (signEnd q reg (YoungDiagram.ofPartition lam) r)).subtype.comp
    f.toLinearMap
  let x := primitive q reg s nu
  let y := primitive q reg r (epsilon r)
  have hcomm := commute_castAdd_natAdd (R := K) (q := q) (a := r) (b := s) y x
  change Module.finrank K (LinearMap.range (rho q reg (r+s) lam
    (castAdd K q r s y * natAdd K q r s x))) = _
  rw [hcomm.eq, map_mul, prefix_test_end q reg r s hSign]
  rw [rank_on_range (signEnd q reg (YoungDiagram.ofPartition lam) r)
    (rho q reg (r+s) lam (natAdd K q r s x)) (rho q reg s nu0 x) f
    (spectator_intertwines q reg r s lam nu0 F hf x)]
  exact primitive_rank q reg s nu0 nu

private theorem rankTest_of_shape (reg : Regular q) (r s : ℕ)
    (hSign : aR q r = p q r • zSign q reg r) (lam : Nat.Partition (r+s))
    (nu0 : Nat.Partition s) (mu0 : YoungDiagram) (hmu : YoungDiagram.ofPartition nu0 = mu0)
    (hsize : mu0.card = s)
    (f : (StandardYoungTableau mu0 → K) ≃ₗ[K] LinearMap.range
      (signEnd q reg (YoungDiagram.ofPartition lam) r))
    (hf : ∀ (j : Fin (mu0.card - 1)) u,
      rep q reg (YoungDiagram.ofPartition lam)
        (T q ⟨r + j.val, by
          have hj := j.isLt
          have := YoungDiagram.card_ofPartition lam
          omega⟩) (f u : Tableau (r+s) lam → K) =
        (f (rep q reg mu0 (T q j) u) : Tableau (r+s) lam → K))
    (nu : Nat.Partition s) :
    rankTest q reg r s lam nu = if nu = nu0 then 1 else 0 := by
  subst mu0
  exact rankTest_eq q reg r s hSign lam nu0 f hf nu

private theorem rankTest_eq_zero (reg : Regular q) (r s : ℕ)
    (hSign : aR q r = p q r • zSign q reg r) (lam : Nat.Partition (r+s))
    (h : LinearMap.range (signEnd q reg (YoungDiagram.ofPartition lam) r) = ⊥)
    (nu : Nat.Partition s) : rankTest q reg r s lam nu = 0 := by
  have hz : signEnd q reg (YoungDiagram.ofPartition lam) r = 0 :=
    LinearMap.range_eq_bot.mp h
  let x := primitive q reg s nu
  let y := primitive q reg r (epsilon r)
  have hcomm := commute_castAdd_natAdd (R := K) (q := q) (a := r) (b := s) y x
  change Module.finrank K (LinearMap.range (rho q reg (r+s) lam
    (castAdd K q r s y * natAdd K q r s x))) = _
  rw [hcomm.eq, map_mul, prefix_test_end q reg r s hSign, hz, mul_zero,
    LinearMap.range_zero, finrank_bot]

private theorem compressed_scalar {A V : Type} [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] (rho' : A →ₐ[K] Module.End K V) {e z x : A}
    (he : IsIdempotentElem e) {beta c : K} (hb : beta ≠ 0)
    (hc : e * z * e = beta • x) (hz : rho' z = c • 1)
    (v : LinearMap.range (rho' e)) :
    rho' x (v : V) = (c / beta) • (v : V) := by
  have hfix : rho' e (v : V) = (v : V) := by
    obtain ⟨w, hw⟩ := v.property
    rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
  have hce := congrArg (fun x' : A => rho' x' (v : V)) hc
  simp only [map_mul, mul_apply_eq_comp, map_smul, LinearMap.smul_apply, hz, hfix,
    one_apply_eq_self] at hce
  have hce' := congrArg (fun w : V => beta⁻¹ • w) hce
  simpa only [smul_smul, inv_mul_cancel₀ hb, one_smul, div_eq_mul_inv, mul_comm c] using hce'.symm

end
end MinimalSpectrum

namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup TauCeti.YoungTableau
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

-- Use the checked sign eigenspace and block parabolic lemmas at this kernel pin.
open private weighted_fixes column_basis_sign from FusedCentrality.FirstColumnSignRestriction
open private block_parabolic block_monotone from FusedCentrality.ParabolicSymmetrizer

theorem colLen_le_card (mu : YoungDiagram) (j : Nat) : mu.colLen j ≤ mu.card := by
  rw [mu.colLen_eq_card]
  exact Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).1)

/-- A sufficiently tall tableau block detects the actual prefix sign sum. -/
theorem prefix_nonzero_on_tableaux (reg : Regular q) (mu : YoungDiagram) (r : Nat)
    (hr : r ≤ mu.colLen 0) : rep q reg mu (a q mu.card r) ≠ 0 := by
  classical
  -- CP v1 Proposition 6.1, p. 25 uses consecutive labels on adjacent
  -- column boxes. In shape (2,1) the first column can carry labels 1,3.
  -- For this argument the specific column-superstandard tableau supplies
  -- the consecutive prefix, as certified by its reading-index formula.
  let t := StandardYoungTableau.colSuperstandard mu
  have ht : ∀ i : Fin mu.card, i.val < r →
      rowIndex t.toTableau i = i.val ∧ colIndex t.toTableau i = 0 := by
    intro i hi
    let box : ↥mu.cells := ⟨(i.val, 0), YoungDiagram.mem_iff_lt_colLen.mpr (hi.trans_le hr)⟩
    have hb : t box = i := by
      apply Fin.ext
      rw [StandardYoungTableau.colSuperstandard_apply_val]
      exact YoungDiagram.readingIndex_zero _ _
    have he : t.toTableau.symm i = box := by
      rw [← hb]
      exact t.toTableau.symm_apply_apply _
    unfold rowIndex colIndex
    rw [he]
    exact ⟨rfl, rfl⟩
  have hv := weighted_fixes q reg (hr.trans (colLen_le_card mu 0))
    (fun i hi => column_basis_sign q reg ht i hi)
  intro h0
  change rep q reg mu ((p q r)⁻¹ • a q mu.card r) (Pi.single t (1 : K)) =
    Pi.single t (1 : K) at hv
  rw [map_smul, h0, smul_zero, LinearMap.zero_apply] at hv
  have hn := congrFun hv t
  simp at hn

private theorem rho_surjective (reg : Regular q) (n : Nat) (lam : Nat.Partition n) :
    Function.Surjective (rho q reg n lam) := by
  classical
  intro A
  let M := LinearMap.toMatrix' A
  let h := (split q reg n).symm (Pi.single lam M)
  refine ⟨h, ?_⟩
  rw [← matrix_rho q reg n lam]
  change Matrix.toLin' ((split q reg n) ((split q reg n).symm (Pi.single lam M)) lam) = A
  rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same]
  exact Matrix.toLin'_toMatrix' A

-- Proposition 7.4 uses CP v1 Theorem 6.5(2), p. 30. Its proof's second
-- singleton condition prints λ ≠ (k₁), although with k₁ = 2 and λ = (1,1)
-- the two equal entries cannot occupy a strict column. The theorem's stated
-- dominance criterion survives. Here the actual Jimbo word ideal supplies
-- the required bound directly, without formalizing that full criterion.
/-- The general height cutoff for a nonzero corner of a word orbit ideal. -/
theorem corner_height (reg : Regular q) {n c : ℕ} (f : Fin n → Fin c)
    (hJ : (permCoxeterSystem n).parabolic (generatorSet f) = fiberSubgroup f)
    (hf : Monotone f) (e : H q n) (he : e ∈ wordIdeal q f)
    (lam : Nat.Partition n) (hc : LinearMap.range (rho q reg n lam e) ≠ ⊥) :
    (YoungDiagram.ofPartition lam).colLen 0 ≤ c := by
  classical
  by_contra! hlarge
  let r := c + 1
  let mu := YoungDiagram.ofPartition lam
  have hr : r ≤ mu.colLen 0 := hlarge
  have hn : r ≤ n := (hr.trans (colLen_le_card mu 0)).trans_eq (YoungDiagram.card_ofPartition lam)
  -- All products here act on the actual principal left ideal, via the
  -- checked comparison with Jimbo words. No assertion about dominance
  -- for a rearranged composition is needed.
  have hkill (x : H q n) : a q n r * (x * e) = 0 := by
    let v : wordIdeal q f := x • (⟨e, he⟩ : wordIdeal q f)
    have h := wordMap_intertwines q f hJ hf (a q n r) v
    rw [prefix_annihilates_words q reg (Nat.lt_succ_self c) hn, LinearMap.zero_apply] at h
    have hv : a q n r • v = 0 :=
      wordMap_injective q f hJ (h.symm.trans (map_zero _).symm)
    exact congrArg Subtype.val hv
  let R := rho q reg n lam
  have he0 : R e ≠ 0 := fun h => hc (LinearMap.range_eq_bot.mpr h)
  have ha0 : R (a q n r) ≠ 0 := by
    change rep q reg mu ((AlgEquiv.cast (R := K) (A := H q)
      (YoungDiagram.card_ofPartition lam).symm) (a q n r)) ≠ 0
    rw [cast_a]
    exact prefix_nonzero_on_tableaux q reg mu r hr
  obtain ⟨v, hve⟩ : ∃ v, R e v ≠ 0 := by
    by_contra! hn
    exact he0 (LinearMap.ext fun v => hn v)
  obtain ⟨w, hwa⟩ : ∃ w, R (a q n r) w ≠ 0 := by
    by_contra! hn
    exact ha0 (LinearMap.ext fun w => hn w)
  obtain ⟨t, ht⟩ : ∃ t, R e v t ≠ 0 := by
    by_contra! hn
    exact hve (funext hn)
  let L : Module.End K (Tableau n lam → K) :=
    (R e v t)⁻¹ • (LinearMap.smulRight (LinearMap.proj t) w)
  have hL : L (R e v) = w := by
    change ((R e v t)⁻¹ : K) • ((R e v t) • w) = _
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
  obtain ⟨x, hx⟩ := rho_surjective q reg n lam L
  change R x = L at hx
  apply hwa
  calc
    R (a q n r) w = R (a q n r) (R x (R e v)) :=
      congrArg (R (a q n r)) ((LinearMap.congr_fun hx (R e v)).trans hL).symm
    _ = R (a q n r * (x * e)) v := by rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    _ = 0 := by rw [hkill, map_zero, LinearMap.zero_apply]

abbrev blockColour {c : ℕ} (k : Fin c → Nat) :
    Fin (∑ i, k i) → Fin c := fun x => ((finSigmaFinEquiv (n := k)).symm x).1

theorem blockColour_mono {c : ℕ} (k : Fin c → Nat) : Monotone (blockColour k) :=
  block_monotone k

theorem blockColour_parabolic {c : ℕ} (k : Fin c → Nat) :
    (permCoxeterSystem (∑ i, k i)).parabolic (generatorSet (blockColour k)) =
      fiberSubgroup (blockColour k) :=
  block_parabolic k

private theorem weighted_eq_of_parabolic {n c : ℕ} (f : Fin n → Fin c)
    (hp : (permCoxeterSystem n).parabolic (generatorSet f) = fiberSubgroup f) :
    letI := Fintype.ofFinite (fiberSubgroup f)
    parabolicEigenSum (q := q) (permCoxeterSystem n) (generatorSet f) (q : K) =
      ∑ p : fiberSubgroup f, (q : K) ^ (permCoxeterSystem n).length p.val •
        Tw q (permCoxeterSystem n) p.val := by
  classical
  let cs := permCoxeterSystem n
  let S (P : Subgroup (W n)) : H q n :=
    letI := Fintype.ofFinite P
    ∑ x : P, (q : K) ^ cs.length x.val • Tw q cs x.val
  letI := Fintype.ofFinite (cs.parabolic (generatorSet f))
  exact (parabolicEigenSum_eq_sum cs (generatorSet f) (q : K)).trans (congrArg S hp)

/-- The normalization in the reviewed endpoint still belongs to the actual
parabolic word ideal for the given, possibly unsorted, composition. -/
theorem blockIdempotent_mem_wordIdeal {c : ℕ} (k : Fin c → Nat) (z : K) :
    letI := Fintype.ofFinite (fiberSubgroup (blockColour k))
    z • (∑ p : fiberSubgroup (blockColour k), (q : K) ^
      (permCoxeterSystem (∑ i, k i)).length p.val • Tw q (permCoxeterSystem (∑ i, k i)) p.val)
      ∈ wordIdeal q (blockColour k) := by
  classical
  rw [← weighted_eq_of_parabolic q _ (blockColour_parabolic k)]
  refine (mem_permutationModule_iff (q := q) (permCoxeterSystem (∑ i, k i))
    (generatorSet (blockColour k)) _).mpr ⟨algebraMap K (H q (∑ i, k i)) z, ?_⟩
  exact (Algebra.smul_def z _).symm

end
end MinimalSpectrum

namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

abbrev FirstInput (reg : Regular q) (r m : ℕ) : Prop :=
  ∀ (shape : YoungDiagram) (hsize : shape.card = m),
    let V := TauCeti.StandardYoungTableau shape → K
    let ρ := TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
      (fun d hd _ => reg d hd)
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
          (fun d hd _ => reg d hd)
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

abbrev SignInput (reg : Regular q) (r s : ℕ) : Prop :=
  let m := r + s
  let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
  let B := TensorProduct K (H r) (H s)
  let inclusion : B →ₐ[K] H m :=
    Algebra.TensorProduct.lift
      (TauCeti.TypeAHeckeAlgebra.castAdd K q r s)
      (TauCeti.TypeAHeckeAlgebra.natAdd K q r s)
      (TauCeti.TypeAHeckeAlgebra.commute_castAdd_natAdd (R := K) (q := q))
  let Tableau := fun (n : Nat) (lam : Nat.Partition n) =>
    TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)
  let row := fun (n : Nat) (lam : Nat.Partition n) =>
    TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
  let split := fun n : Nat =>
    TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
      (fun d hd _ => reg d hd)
  let block := fun (n : Nat) (lam : Nat.Partition n) =>
    LinearMap.comp (LinearMap.proj lam) (AlgEquiv.toLinearMap (split n))
  let trace := fun n : Nat =>
    TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
  let traceB : B →ₗ[K] K :=
    LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid K K))
      (TensorProduct.map (trace r) (trace s))
  let primitive := fun (n : Nat) (lam : Nat.Partition n) =>
    (AlgEquiv.symm (split n)) (Pi.single lam (Matrix.single (row n lam) (row n lam) (1 : K)))
  let primitiveB := fun (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
    TensorProduct.tmul K (primitive r alpha) (primitive s nu)
  let schur := fun (n : Nat) (lam : Nat.Partition n) => (trace n (primitive n lam))⁻¹
  let schurB := fun (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
    (traceB (primitiveB alpha nu))⁻¹
  let epsilon := TauCeti.Nat.Partition.ones r
  let zSign : H r :=
    (AlgEquiv.symm (split r)) (Pi.single epsilon (1 : Matrix (Tableau r epsilon) (Tableau r epsilon) K))
  let signScalar : K := -((q⁻¹ : Units K) : K)
  let csR := TauCeti.permCoxeterSystem r
  let aR : H r := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
    (fun w => signScalar ^ CoxeterSystem.length csR w • TauCeti.TypeAHeckeAlgebra.Tw q csR w)
  let pR : K := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
    (fun w => ((q⁻¹ : Units K) : K) ^ (2 * CoxeterSystem.length csR w))
  let cs := TauCeti.permCoxeterSystem m
  let prefixIndices : Set (Fin (m - 1)) :=
    {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
  let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs prefixIndices signScalar
  let minimum := CoxeterSystem.IsMinimalCosetRep cs (TauCeti.blockParabolicSet r s)
  letI : DecidablePred minimum := Classical.decPred minimum
  let D := Finset.filter minimum (Finset.univ : Finset (Equiv.Perm (Fin m)))
  let Tw : Equiv.Perm (Fin m) → H m := TauCeti.TypeAHeckeAlgebra.Tw q cs
  let Z := Finset.sum D (fun d => Tw d * a * Tw (d⁻¹))
  let multiplicity := fun (lam : Nat.Partition m) (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
    Module.finrank K
      (LinearMap.range (Matrix.toLin' (block m lam (inclusion (primitiveB alpha nu)))))
  (∀ i : Fin (r - 1),
    block r epsilon (TauCeti.TypeAHeckeAlgebra.T q i) =
      signScalar • (1 : Matrix (Tableau r epsilon) (Tableau r epsilon) K)) ∧
  aR = pR • zSign ∧
  pR = schur r epsilon ∧
  (∀ (alpha : Nat.Partition r) (nu : Nat.Partition s),
    schurB alpha nu = schur r alpha * schur s nu) ∧
  (∀ lam : Nat.Partition m,
    block m lam Z =
      (schur m lam * Finset.sum Finset.univ (fun nu : Nat.Partition s =>
        (multiplicity lam epsilon nu : K) / schur s nu)) •
        (1 : Matrix (Tableau m lam) (Tableau m lam) K))

end
end MinimalSpectrum

namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

open private schur_ne_zero from FusedCentrality.SignSchurNormalization

private theorem norm_acts (reg : Regular q) (r s : ℕ)
    (hnorm : SignInput q reg r s) (lam : Nat.Partition (r+s)) :
    rho q reg (r+s) lam (Z q r s) =
      (schur q reg (r+s) lam * ∑ nu : Nat.Partition s,
        (rankTest q reg r s lam nu : K) / schur q reg s nu) • 1 := by
  classical
  let cs := permCoxeterSystem (r+s)
  let inc := Algebra.TensorProduct.lift (castAdd K q r s) (natAdd K q r s)
    commute_castAdd_natAdd
  have htest (nu : Nat.Partition s) :
      inc (primitive q reg r (epsilon r) ⊗ₜ[K] primitive q reg s nu) =
        test q reg r s nu := Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hh := hnorm.2.2.2.2 lam
  change split q reg (r+s) (Z q r s) lam =
    (schur q reg (r+s) lam * ∑ nu : Nat.Partition s,
      (Module.finrank K (LinearMap.range (Matrix.toLin' (split q reg (r+s)
      (inc (primitive q reg r (epsilon r) ⊗ₜ[K] primitive q reg s nu)) lam))) : K) /
        schur q reg s nu) • 1 at hh
  have heq : ∀ nu : Nat.Partition s,
      Module.finrank K (LinearMap.range (Matrix.toLin' (split q reg (r+s)
        (inc (primitive q reg r (epsilon r) ⊗ₜ[K] primitive q reg s nu)) lam))) =
        rankTest q reg r s lam nu := by
    intro nu
    rw [htest, matrix_rho]
  rw [← matrix_rho q reg (r+s) lam, hh, map_smul]
  simp only [heq]
  congr 1
  change Matrix.toLinAlgEquiv' (R := K) (n := Tableau (r+s) lam) 1 = 1
  exact map_one _

private theorem evaluate (reg : Regular q) {m r s : ℕ} (hm : r+s = m)
    (hfirst : FirstInput q reg r m) (hnorm : SignInput q reg r s)
    (e X : H q m) (he : IsIdempotentElem e) (beta : K) (hb : beta ≠ 0)
    (hcomp : e * ((AlgEquiv.cast (R := K) (A := H q) hm) (Z q r s)) * e = beta • X)
    (lam : Nat.Partition m) :
    let mu := YoungDiagram.ofPartition lam
    let rho' := rho q reg m lam
    let corner := LinearMap.range (rho' e)
    (mu.colLen 0 < r → ∀ v : corner, rho' X (v : Tableau m lam → K) = 0) ∧
    (mu.colLen 0 = r → ∃ nu : Nat.Partition s,
      (∀ row : Nat, (YoungDiagram.ofPartition nu).rowLen row = mu.rowLen row - 1) ∧
      let scalar := schur q reg m lam / (beta * schur q reg s nu)
      scalar ≠ 0 ∧ ∀ v : corner, rho' X (v : Tableau m lam → K) =
        scalar • (v : Tableau m lam → K)) := by
  classical
  subst m
  change e * Z q r s * e = beta • X at hcomp
  intro mu rho' corner
  have hacts := norm_acts q reg r s hnorm lam
  have hSign : aR q r = p q r • zSign q reg r := hnorm.2.1
  have hparts := hfirst mu (YoungDiagram.card_ofPartition lam)
  refine ⟨?_, ?_⟩
  · intro hsmall v
    have hbot : LinearMap.range (signEnd q reg mu r) = ⊥ := hparts.1 hsmall
    have hzero (nu : Nat.Partition s) : rankTest q reg r s lam nu = 0 :=
      rankTest_eq_zero q reg r s hSign lam hbot nu
    have hZ : rho' (Z q r s) = (0 : K) • 1 := by
      rw [hacts]
      simp [hzero]
    simpa using compressed_scalar rho' he hb hcomp (c := 0) hZ v
  · intro heq
    obtain ⟨nu, hsize, hrows, f, _, hf⟩ := hparts.2 heq
    have hsize' : nu.card = s := by simpa using hsize
    let nu0 := nu.toPartition hsize'
    have hn : YoungDiagram.ofPartition nu0 = nu := YoungDiagram.ofPartition_toPartition hsize'
    have hrows' : ∀ i, (YoungDiagram.ofPartition nu0).rowLen i = mu.rowLen i - 1 := by
      rw [hn]
      exact hrows
    have hRank (eta : Nat.Partition s) : rankTest q reg r s lam eta = if eta = nu0 then 1 else 0 :=
      rankTest_of_shape q reg r s hSign lam nu0 nu hn hsize' f hf eta
    let c := schur q reg (r+s) lam / schur q reg s nu0
    have hZ : rho' (Z q r s) = c • 1 := by
      rw [hacts]
      congr 1
      dsimp only [c]
      rw [Finset.sum_eq_single nu0]
      · rw [hRank, if_pos rfl, Nat.cast_one, div_eq_mul_inv, one_mul, div_eq_mul_inv]
      · intro eta _ hne
        rw [hRank, if_neg hne, Nat.cast_zero, zero_div]
      · simp
    have hnz := schur_ne_zero q reg s nu0
    have hml := schur_ne_zero q reg (r+s) lam
    refine ⟨nu0, hrows', div_ne_zero hml (mul_ne_zero hb hnz), fun v => ?_⟩
    have hv := compressed_scalar rho' he hb hcomp hZ v
    rwa [show c / beta = schur q reg (r+s) lam / (beta * schur q reg s nu0) by
      dsimp only [c]; simp [div_eq_mul_inv, mul_comm, mul_assoc]] at hv

-- Proposition 5.1 and equation (12) use the same right D_J representatives.
-- The logical cut test in the compression endpoint is the disjunction
-- defining blockParabolicSet after transport of the ambient strand count.
private theorem cut_eq (r s : ℕ) :
    {i : Fin (r+s-1) | ((strand i).val < r ↔ (strandSucc i).val < r)} =
      blockParabolicSet r s := by
  ext i
  simp only [Set.mem_setOf_eq, val_strand, val_strandSucc, mem_blockParabolicSet]
  omega

private theorem cast_norm {m r s : ℕ} (hm : r+s=m) :
    (AlgEquiv.cast (R := K) (A := H q) hm) (Z q r s) =
      let cs := permCoxeterSystem m
      let J : Set (Fin (m-1)) := {i | ((strand i).val < r ↔ (strandSucc i).val < r)}
      let pred := cs.IsMinimalCosetRep J
      letI := Classical.decPred pred
      ∑ d ∈ Finset.univ.filter pred, Tw q cs d * a q m r * Tw q cs d⁻¹ := by
  subst m
  have hcut := cut_eq r s
  dsimp only
  rw [hcut]
  rfl

end
end MinimalSpectrum

namespace MinimalSpectrum

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.BraidGroup
open scoped BigOperators TensorProduct

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

private theorem endpoint (reg : Regular q) (N : Nat) (hN : 2 ≤ N)
    (hsign : ∀ s, SignInput q reg (N+1) s)
    (hfirst : ∀ (k : Fin (N+1) → Nat), (∀ i, 0 < k i) →
      FirstInput q reg (N+1) (∑ i, k i)) :
  let r := N + 1
  ∀ (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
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
        reg (j + 1) (Nat.succ_pos j)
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
    let X : H m := e * (↑Gamma : H m) * a * (↑(Gamma⁻¹) : H m) * e
    let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
    let schur := fun (n : Nat) (lam : Nat.Partition n) =>
      let split := TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
        (fun d hd _ => reg d hd)
      let t := TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
      let primitive := (AlgEquiv.symm split) (Pi.single lam (Matrix.single t t (1 : K)))
      (TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
        primitive)⁻¹
    ∀ lam : Nat.Partition m,
      let shape := YoungDiagram.ofPartition lam
      let V := TauCeti.StandardYoungTableau shape → K
      let cast : H m ≃ₐ[K] H shape.card :=
        AlgEquiv.cast (A := H) (Eq.symm (YoungDiagram.card_ofPartition lam))
      let ρ : H m →ₐ[K] Module.End K V :=
        AlgHom.comp (TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
          (fun d hd _ => reg d hd)) (AlgEquiv.toAlgHom cast)
      let corner : Submodule K V := LinearMap.range (ρ e)
      corner ≠ ⊥ →
        shape.colLen 0 ≤ r ∧
        (shape.colLen 0 < r → ∀ v : ↥corner, ρ X (v : V) = 0) ∧
        (shape.colLen 0 = r →
          ∃ nu : Nat.Partition (m - r),
            (∀ row : Nat, (YoungDiagram.ofPartition nu).rowLen row = shape.rowLen row - 1) ∧
            let scalar := schur m lam / (beta * schur (m - r) nu)
            scalar ≠ 0 ∧ ∀ v : ↥corner, ρ X (v : V) = scalar • (v : V)) := by
  classical
  intro r k hk m H cs qInteger QP hQP coordinates P e prefixIndices a b word Gamma X
    beta schur lam shape V cast ρ corner hcorner
  have hr : 2 ≤ r := by dsimp only [r]; omega
  have hrm : r ≤ m := by
    calc
      r = ∑ _ : Fin r, (1 : Nat) := by simp
      _ ≤ ∑ i : Fin r, k i := Finset.sum_le_sum (fun i _ => hk i)
      _ = m := rfl
  let s := m - r
  have hm : r + s = m := Nat.add_sub_of_le hrm
  obtain ⟨_, _, he, _⟩ := ParabolicSymmetrizer K q N hr k hk hQP
  have hb : beta ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    simpa only [qInteger, additiveContent_natCast] using reg (k i) (hk i)
  have hc := ExactParabolicCompression K q N hr k hk hQP
  have hcomp : e * ((AlgEquiv.cast (R := K) (A := MinimalSpectrum.H q) hm)
      (Z q r s)) * e = beta • X := by
    rw [cast_norm]
    exact hc
  have hHeight : shape.colLen 0 ≤ r := by
    by_cases hm_eq : m = r
    · exact (colLen_le_card shape 0).trans_eq ((YoungDiagram.card_ofPartition lam).trans hm_eq)
    exact corner_height q reg (blockColour k) (blockColour_parabolic k) (blockColour_mono k) e
      (blockIdempotent_mem_wordIdeal q k _) lam hcorner
  exact ⟨hHeight, evaluate q reg hm (hfirst k hk) (hsign s) e X he beta hb hcomp lam⟩

end
end MinimalSpectrum

theorem MinimalKernelSpectrum : (
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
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
      let X : H m := e * (↑Gamma : H m) * a * (↑(Gamma⁻¹) : H m) * e
      let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let schur := fun (n : Nat) (lam : Nat.Partition n) =>
        let split := TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
          (fun d hd _ => regular d hd)
        let t := TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
        let primitive := (AlgEquiv.symm split) (Pi.single lam (Matrix.single t t (1 : K)))
        (TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
          primitive)⁻¹
      ∀ lam : Nat.Partition m,
        let shape := YoungDiagram.ofPartition lam
        let V := TauCeti.StandardYoungTableau shape → K
        let cast : H m ≃ₐ[K] H shape.card :=
          AlgEquiv.cast (A := H) (Eq.symm (YoungDiagram.card_ofPartition lam))
        let ρ : H m →ₐ[K] Module.End K V :=
          AlgHom.comp (TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
            (fun d hd _ => regular d hd)) (AlgEquiv.toAlgHom cast)
        let corner : Submodule K V := LinearMap.range (ρ e)
        corner ≠ ⊥ →
          shape.colLen 0 ≤ r ∧
          (shape.colLen 0 < r → ∀ v : ↥corner, ρ X (v : V) = 0) ∧
          (shape.colLen 0 = r →
            ∃ nu : Nat.Partition (m - r),
              (∀ row : Nat, (YoungDiagram.ofPartition nu).rowLen row = shape.rowLen row - 1) ∧
              let scalar := schur m lam / (beta * schur (m - r) nu)
              scalar ≠ 0 ∧ ∀ v : ↥corner, ρ X (v : V) = scalar • (v : V))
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
  -- Proposition 7.4. Use the two original parameter arms and preserve
  -- the full complex and rational function regularity witnesses.
  constructor
  · intro q hq N hN
    have reg : MinimalSpectrum.Regular q := by
      intro d hd
      rcases hq with h | h
      · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
      · intro hz
        have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
          (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
        rw [hz, mul_zero, zpow_natCast] at hmul
        exact h d hd (sub_eq_zero.mp hmul.symm)
    exact MinimalSpectrum.endpoint q reg N hN (SignSchurNormalization.1 q hq N hN)
      (FirstColumnSignRestriction.1 q hq N hN)
  · intro N hN
    let q : (RatFunc Complex)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    have reg : MinimalSpectrum.Regular q := by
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
    exact MinimalSpectrum.endpoint q reg N hN (SignSchurNormalization.2 N hN)
      (FirstColumnSignRestriction.2 N hN))

#print axioms MinimalKernelSpectrum
#print axioms MinimalSpectrum.wordMap_intertwines
#print axioms MinimalSpectrum.range_wordMap
#print axioms MinimalSpectrum.prefix_annihilates_words
#print axioms MinimalSpectrum.corner_height
