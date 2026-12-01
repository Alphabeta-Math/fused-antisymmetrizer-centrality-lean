import Supplementary.PermParabolic
import TauCeti.GroupTheory.Perm.FiberSubgroup

open TauCeti TauCeti.BraidGroup

-- Entirely local two-block connection. Neither block must be nonempty.
theorem cut_fiber_eq_parabolic (r m : Nat) (hrm : r ≤ m) :
    fiberSubgroup (fun x : Fin m => if x.val < r then (0 : Fin 2) else 1) =
    (permCoxeterSystem m).parabolic
      {i | (if (strand i).val < r then (0 : Fin 2) else 1) =
        (if (strandSucc i).val < r then (0 : Fin 2) else 1)} := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have hI : {i : Fin (r+l-1) |
      (if (strand i).val < r then (0 : Fin 2) else 1) =
        (if (strandSucc i).val < r then (0 : Fin 2) else 1)} = blockParabolicSet r l := by
    ext i
    simp only [Set.mem_setOf_eq, val_strand, val_strandSucc, mem_blockParabolicSet]
    by_cases h : i.val < r <;> by_cases h' : i.val + 1 < r <;> simp [h, h'] <;> omega
  rw [hI, permCoxeterSystem_parabolic_blockParabolicSet]
  ext w
  rw [mem_fiberSubgroup, Equiv.Perm.mem_range_finSumPermHom_iff]
  apply forall_congr'
  intro x
  by_cases h : (w x).val < r <;> by_cases h' : x.val < r <;> simp [h, h']

-- In particular r=m is included: the second block has size zero.
example (r : Nat) :
    fiberSubgroup (fun x : Fin r => if x.val < r then (0 : Fin 2) else 1) =
      (permCoxeterSystem r).parabolic
        {i | (if (strand i).val < r then (0 : Fin 2) else 1) =
          (if (strandSucc i).val < r then (0 : Fin 2) else 1)} :=
  cut_fiber_eq_parabolic r r le_rfl

#print axioms cut_fiber_eq_parabolic
