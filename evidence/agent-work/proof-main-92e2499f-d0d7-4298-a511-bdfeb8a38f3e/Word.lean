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

private theorem word_injective (f : Fin n → Fin c)
    (hJ : (permCoxeterSystem n).parabolic (generatorSet f) = fiberSubgroup f) :
    Function.Injective (fun d : minima f => word f d.val) := by
  intro d e h
  apply Subtype.ext
  apply (permCoxeterSystem n).IsMinimalCosetRep.eq_of_inv_mul_mem d.property e.property
  rw [hJ, mem_fiberSubgroup]
  intro x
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
    Module.Basis.constr_basis _ _ _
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
        lt_of_le_of_ne hle he.symm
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
    Module.Basis.constr_basis _ _ _
  change (wordMap q f).range = _
  rw [← Submodule.map_top, ← B.span_eq, Submodule.map_span]
  simp only [Set.image_range, Function.comp_def, hF]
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
