import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

namespace ParabolicCurlIndexLocal

open TauCeti

private abbrev cutPart {m : ℕ} (r : ℕ) (x : Fin m) : Fin 2 :=
  if x.val < r then 0 else 1

private theorem cutPart_eq_iff {m r : ℕ} {x y : Fin m} :
    cutPart r x = cutPart r y ↔ (x.val < r ↔ y.val < r) := by
  by_cases hx : x.val < r <;> by_cases hy : y.val < r <;> simp [cutPart, hx, hy]

private theorem cut_parabolic {m r : ℕ} (hrm : r ≤ m) :
    fiberSubgroup (cutPart (m := m) r) =
      (permCoxeterSystem m).parabolic
        {i | cutPart r (BraidGroup.strand i) = cutPart r (BraidGroup.strandSucc i)} := by
  -- The configured OwnerReuse import supplies the checked Supplementary.PermParabolic
  -- adapter. Split m into two symbolic sizes, allowing an empty final interval.
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have hindices :
      {i | cutPart (m := r + l) r (BraidGroup.strand i) =
        cutPart r (BraidGroup.strandSucc i)} = blockParabolicSet r l := by
    ext i
    change cutPart r (BraidGroup.strand i) = cutPart r (BraidGroup.strandSucc i) ↔
      i ∈ blockParabolicSet r l
    rw [cutPart_eq_iff, BraidGroup.val_strand, BraidGroup.val_strandSucc, mem_blockParabolicSet]
    omega
  rw [hindices, permCoxeterSystem_parabolic_blockParabolicSet]
  ext w
  simp only [mem_fiberSubgroup, cutPart_eq_iff, Equiv.Perm.mem_range_finSumPermHom_iff]

example (r : ℕ) :
    fiberSubgroup (cutPart (m := r) r) =
      (permCoxeterSystem r).parabolic
        {i | cutPart r (BraidGroup.strand i) = cutPart r (BraidGroup.strandSucc i)} :=
  cut_parabolic le_rfl

#print axioms cut_parabolic

end ParabolicCurlIndexLocal
