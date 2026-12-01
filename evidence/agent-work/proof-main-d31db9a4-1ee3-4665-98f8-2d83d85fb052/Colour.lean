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
  rw [hw, jimbo_T, KnotTheory.jimboGenerator_single_one, hswap, he, hl]
  by_cases h : w j = w k
  · simp only [if_pos h, map_smul, show L (Finsupp.single (R w) (1 : K)) = tensorWord w from
      reverse_single_to_tensor w]
  · rw [if_neg h, if_neg h]
    have hmain : L (Finsupp.single (R (w ∘ Equiv.swap j k)) (1 : K)) =
        tensorWord (w ∘ Equiv.swap j k) := reverse_single_to_tensor _
    have hrest : L (Finsupp.single (R w) (1 : K)) = tensorWord w := reverse_single_to_tensor w
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [if_neg (not_lt_of_ge hlt.le), if_pos hlt, map_add, map_smul, hmain, hrest]
    · rw [if_pos hgt, if_neg (not_lt_of_ge hgt.le), hmain]

end
end MinimalGeneration
