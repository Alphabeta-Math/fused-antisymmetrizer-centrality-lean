import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.ParabolicMinimalRepresentatives
import FusedCentrality.HeckeStandardBasisMultiplication
import FusedCentrality.ParabolicHeckeSubalgebra

namespace FusedParabolicLength

open TauCeti TauCeti.TypeAHeckeAlgebra

private theorem basis_partition {m : ℕ} {R : Type*} [CommRing R] (q : Rˣ)
    {C : Type*} (tag : Equiv.Perm (Fin m) → C) :
    let H := TypeAHeckeAlgebra R q m
    let W := Equiv.Perm (Fin m)
    let lift : W → H := Tw q (permCoxeterSystem m)
    let piece (i : C) := Submodule.span R (lift '' {w : W | tag w = i})
    iSupIndep piece ∧ iSup piece = ⊤ := by
  intro H W lift piece
  let line (w : W) := Submodule.span R {lift w}
  have hsplit (i : C) : piece i = ⨆ w ∈ {w : W | tag w = i}, line w := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨w, hw, rfl⟩
      exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw
        (Submodule.subset_span (Set.mem_singleton _)))
    · refine iSup_le fun w => iSup_le fun hw => ?_
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨w, hw, rfl⟩)
  -- Group the independent standard basis lines by their double-coset label.
  have hind : iSupIndep line := (linearIndependent_Tw (q := q)
    (permCoxeterSystem m)).iSupIndep_span_singleton
  constructor
  · rw [iSupIndep_def]
    intro i
    have hdis : Disjoint {w : W | tag w = i} {w : W | tag w ≠ i} :=
      Set.disjoint_left.mpr fun _ hw hn => hn hw
    have hrest : (⨆ j, ⨆ (_ : j ≠ i), piece j) ≤ ⨆ w ∈ {w : W | tag w ≠ i}, line w := by
      refine iSup_le fun j => iSup_le fun hj => ?_
      rw [hsplit j]
      refine iSup_le fun w => iSup_le fun hw => ?_
      exact le_iSup_of_le w (le_iSup_of_le (show tag w ≠ i from hw.trans_ne hj) le_rfl)
    rw [hsplit i]
    exact (hind.disjoint_biSup_biSup hdis).mono_right hrest
  · apply top_unique
    rw [← span_range_Tw (q := q) (permCoxeterSystem m)]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact Submodule.mem_iSup_of_mem (tag w) (Submodule.subset_span ⟨w, rfl, rfl⟩)

private theorem right_stable {m : ℕ} {R : Type*} [CommRing R] (q : Rˣ)
    {Q : Set (Fin (m - 1))} {S : Set (Equiv.Perm (Fin m))}
    (hS : ∀ i ∈ Q, ∀ w ∈ S, w * (permCoxeterSystem m).simple i ∈ S)
    {x b : TypeAHeckeAlgebra R q m}
    (hx : x ∈ Submodule.span R (Tw q (permCoxeterSystem m) '' S))
    (hb : b ∈ parabolic q Q) :
    x * b ∈ Submodule.span R (Tw q (permCoxeterSystem m) '' S) := by
  let cs := permCoxeterSystem m
  have hgen (i) (hi : i ∈ Q) (y : TypeAHeckeAlgebra R q m)
      (hy : y ∈ Submodule.span R (Tw q cs '' S)) :
      y * T q i ∈ Submodule.span R (Tw q cs '' S) := by
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      have htarget : Tw q cs (w * cs.simple i) ∈ Submodule.span R (Tw q cs '' S) :=
        Submodule.subset_span ⟨_, hS i hi w hw, rfl⟩
      by_cases h : cs.IsRightDescent w i
      · rw [Tw_mul_T_of_isRightDescent cs h]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)) htarget
      · rw [Tw_mul_T_of_not_isRightDescent cs h]
        exact htarget
    | zero => simp
    | add _ _ _ _ hy hz => simpa only [add_mul] using add_mem hy hz
    | smul r _ _ hy => simpa only [smul_mul_assoc] using Submodule.smul_mem _ r hy
  rw [parabolic_def] at hb
  induction hb using Algebra.adjoin_induction generalizing x with
  | mem _ hb =>
    obtain ⟨i, hi, rfl⟩ := hb
    exact hgen i hi x hx
  | algebraMap r => simpa only [Algebra.smul_def, Algebra.commutes] using Submodule.smul_mem _ r hx
  | add _ _ _ _ hb hb' => simpa only [mul_add] using add_mem (hb hx) (hb' hx)
  | mul y z _ _ hy hz => simpa only [mul_assoc] using hz (hy hx)

/-- Both parabolic actions preserve a double-coset span at every parameter. -/
theorem doubleCoset_stable {m : ℕ} {R : Type*} [CommRing R] (q : Rˣ)
    (I Q : Set (Fin (m - 1))) (d : Equiv.Perm (Fin m)) :
    let cs := permCoxeterSystem m
    let P := cs.parabolic I
    let J := cs.parabolic Q
    let S := {w | DoubleCoset.mk P J w = DoubleCoset.mk P J d}
    let H := TypeAHeckeAlgebra R q m
    let D := Submodule.span R (Tw q cs '' S)
    ∀ (x : H), x ∈ D →
      (∀ a : H, a ∈ parabolic q I → a * x ∈ D) ∧
      (∀ b : H, b ∈ parabolic q Q → x * b ∈ D) := by
  intro cs P J S H D x hx
  -- Manuscript §2 and §4 use Hecke summands. On either side, a simple
  -- generator acts by standard-basis terms whose permutations stay in the coset.
  constructor
  · intro a ha
    exact mul_mem_span_image_Tw cs
      (fun i hi w hw => (DoubleCoset.mk_mem_mul ⟨_, cs.simple_mem_parabolic hi⟩ w).trans hw)
      ha hx
  · intro b hb
    exact right_stable q
      (fun i hi w hw => (DoubleCoset.mk_mul_mem ⟨_, cs.simple_mem_parabolic hi⟩ w).trans hw)
      hx hb

end FusedParabolicLength
