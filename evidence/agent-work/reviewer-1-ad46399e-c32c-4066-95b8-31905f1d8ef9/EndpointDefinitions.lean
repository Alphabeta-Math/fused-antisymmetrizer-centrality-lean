import Mathlib.Data.Fin.Basic
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

theorem prefixGeneratorIndex {m r : Nat} (j : Fin (m - 1)) :
    (TauCeti.BraidGroup.strandSucc j).val < r ↔ j.val + 1 < r := by
  rw [TauCeti.BraidGroup.val_strandSucc]

theorem shuffleFactorIndex {m r : Nat} (i : Fin r) (b : Nat) (j : Fin (m - 1)) :
    j ∈ List.filter (fun t : Fin (m - 1) => decide (i.val ≤ t.val ∧ t.val < b))
      (List.reverse (List.finRange (m - 1))) ↔
      i.val + 1 ≤ j.val + 1 ∧ j.val + 1 ≤ b := by
  simp only [List.mem_filter, List.mem_reverse, List.mem_finRange, true_and, decide_eq_true_eq]
  omega

theorem reversedColours {m N : Nat} (w : Fin m → Fin N) (j k : Fin m) :
    (Fin.rev (w k) < Fin.rev (w j)) ↔ w j < w k :=
  Fin.rev_lt_rev
