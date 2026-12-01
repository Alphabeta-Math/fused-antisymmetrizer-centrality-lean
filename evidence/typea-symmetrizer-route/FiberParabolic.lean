import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.RightCosetShuffleDichotomy

open TauCeti TauCeti.BraidGroup

-- Scoped local connection; the native workflow owns endpoint intake.
theorem monotone_fiber_eq_standard_parabolic {n : Nat} {ι : Type*} [LinearOrder ι]
    (f : Fin n → ι) (hf : Monotone f) :
    (permCoxeterSystem n).parabolic {i | f (strand i) = f (strandSucc i)} =
      fiberSubgroup f := by
  let cs := permCoxeterSystem n
  let J : Set (Fin (n-1)) := {i | f (strand i) = f (strandSucc i)}
  have hle : cs.parabolic J ≤ fiberSubgroup f := by
    rw [cs.parabolic_le_iff]
    intro i hi
    rw [permCoxeterSystem_simple, transposition_eq_swap]
    exact swap_mem_fiberSubgroup hi
  apply le_antisymm hle
  intro w hw
  induction hn : cs.length w generalizing w with
  | zero =>
    have hw1 : w = 1 := cs.length_eq_zero_iff.mp hn
    exact hw1 ▸ (cs.parabolic J).one_mem
  | succ z ih =>
    have hw1 : w ≠ 1 := by intro h; simp [h] at hn
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
    have hd := isRightDescent_permCoxeterSystem_iff.mp hi
    have hfi : i ∈ J := by
      change f (strand i) = f (strandSucc i)
      have hp := mem_fiberSubgroup.mp hw
      apply le_antisymm (hf (by exact Fin.le_def.mpr (by simp [val_strand, val_strandSucc])))
      simpa only [hp] using hf hd.le
    have hsi := cs.simple_mem_parabolic hfi
    have hwi : w * cs.simple i ∈ fiberSubgroup f :=
      (fiberSubgroup f).mul_mem hw (hle hsi)
    have hlen : cs.length (w * cs.simple i) = z := by
      have h := cs.isRightDescent_iff.mp hi
      omega
    have hind := ih hwi hlen
    have h := (cs.parabolic J).mul_mem hind hsi
    simpa only [cs, permCoxeterSystem_simple, mul_transposition_mul_self] using h

#print axioms monotone_fiber_eq_standard_parabolic
