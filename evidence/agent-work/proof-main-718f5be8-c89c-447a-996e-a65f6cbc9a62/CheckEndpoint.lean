import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.TypeACoxeterPresentationAndLength
import FusedCentrality.ParabolicMinimalRepresentatives

set_option maxHeartbeats 2000000

open TauCeti.BraidGroup in
private theorem rightCosetShuffleAtCut {r m : Nat} (hrm : r ≤ m)
    (d : Equiv.Perm (Fin m)) :
    (TauCeti.permCoxeterSystem m).IsMinimalCosetRep
        {j | ((strand j : Nat) < r ↔ (strandSucc j : Nat) < r)} d ↔
      ∀ x y : Fin m, x < y → ((x : Nat) < r ↔ (y : Nat) < r) → d x < d y := by
  -- Use the compiled two-block criterion, allowing the second block to be empty.
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have hJ : {j : Fin (r + l - 1) | ((strand j : Nat) < r ↔ (strandSucc j : Nat) < r)} =
      TauCeti.blockParabolicSet r l := by
    ext j
    simp only [Set.mem_ofPred_eq, val_strand, val_strandSucc, TauCeti.mem_blockParabolicSet]
    omega
  rw [hJ, TauCeti.isMinimalCosetRep_blockParabolicSet_iff]
  constructor
  · rintro ⟨hleft, hright⟩ x y hxy hpart
    by_cases hx : (x : Nat) < r
    · let u : Fin r := ⟨x, hx⟩
      let v : Fin r := ⟨y, hpart.mp hx⟩
      exact hleft (show u < v from hxy)
    · have hy : r ≤ (y : Nat) := Nat.le_of_not_gt (fun hy => hx (hpart.mpr hy))
      have hx' : r ≤ (x : Nat) := Nat.le_of_not_gt hx
      have hxBound := x.isLt
      have hyBound := y.isLt
      let u : Fin l := ⟨(x : Nat) - r, by omega⟩
      let v : Fin l := ⟨(y : Nat) - r, by omega⟩
      have hu : Fin.natAdd r u = x := Fin.ext (Nat.add_sub_of_le hx')
      have hv : Fin.natAdd r v = y := Fin.ext (Nat.add_sub_of_le hy)
      have huv : u < v := by
        change (x : Nat) - r < (y : Nat) - r
        exact Nat.sub_lt_sub_right hx' hxy
      simpa only [hu, hv] using hright huv
  · intro h
    constructor
    · intro x y hxy
      exact h (Fin.castAdd l x) (Fin.castAdd l y) hxy (iff_of_true x.isLt y.isLt)
    · intro x y hxy
      refine h (Fin.natAdd r x) (Fin.natAdd r y) ?_ ?_
      · exact Fin.lt_def.mpr (Nat.add_lt_add_left hxy r)
      · simp only [Fin.val_natAdd]
        omega

theorem RightCosetShuffleDichotomy : (∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ b : Fin r, 0 < k b),
    let m := Finset.sum Finset.univ k
    let cs := TauCeti.permCoxeterSystem m
    let samePart : Fin m → Fin m → Prop := fun x y => (Fin.val x < r ↔ Fin.val y < r)
    let J : Set (Fin (m - 1)) := {j |
      samePart (TauCeti.BraidGroup.strand j) (TauCeti.BraidGroup.strandSucc j)}
    let D := CoxeterSystem.IsMinimalCosetRep cs J
    ∀ (i : Fin (m - 1)) (d : Equiv.Perm (Fin m)), D d →
      let s := CoxeterSystem.simple cs i
      let a := TauCeti.BraidGroup.strand i
      let b := TauCeti.BraidGroup.strandSucc i
      (∀ (x y : Fin m), x < y → samePart x y → d x < d y) ∧
      (¬ samePart (Equiv.symm d a) (Equiv.symm d b) →
        D (s * d) ∧ s * d ≠ d ∧ s * (s * d) = d) ∧
      (samePart (Equiv.symm d a) (Equiv.symm d b) →
        ∃ j ∈ J,
          let t := CoxeterSystem.simple cs j
          d (TauCeti.BraidGroup.strand j) = a ∧
          d (TauCeti.BraidGroup.strandSucc j) = b ∧
          s * d = d * t ∧
          CoxeterSystem.length cs (s * d) = CoxeterSystem.length cs (d * t) ∧
          CoxeterSystem.length cs (d * t) = CoxeterSystem.length cs d + 1)) :=
(by
  intro N r _hr k hk m cs samePart J D i d hd s a b
  have hrm : r ≤ m := by
    calc
      r = ∑ _j : Fin r, 1 := by simp
      _ ≤ m := Finset.sum_le_sum (fun j _ => hk j)
  -- Alphabeta Math, “Parabolic root subsystems and unique coset minima”, step 1.1
  -- uses the minimum in dW_J. Here the native two-block criterion identifies
  -- those minima with increasing restrictions on the two intervals.
  have hshuffle (w : Equiv.Perm (Fin m)) :
      D w ↔ ∀ x y : Fin m, x < y → samePart x y → w x < w y :=
    rightCosetShuffleAtCut hrm w
  have hmono := (hshuffle d).mp hd
  let u := d.symm a
  let v := d.symm b
  have hda : d u = a := d.apply_symm_apply a
  have hdb : d v = b := d.apply_symm_apply b
  have hab : a < b := Fin.lt_def.mpr (Nat.lt_succ_self (i : Nat))
  have hs : s = TauCeti.BraidGroup.transposition i :=
    TauCeti.permCoxeterSystem_simple i
  refine ⟨hmono, ?_, ?_⟩
  · intro hdifferent
    refine ⟨(hshuffle (s * d)).mpr ?_, ?_, cs.simple_mul_simple_cancel_left i⟩
    · intro x y hxy hpart
      have hlt := hmono x y hxy hpart
      have hpair : ¬ (d x = a ∧ d y = b) := by
        rintro ⟨hx, hy⟩
        have hx' : x = u := d.injective (hx.trans hda.symm)
        have hy' : y = v := d.injective (hy.trans hdb.symm)
        rw [hx', hy'] at hpart
        exact hdifferent hpart
      -- Swapping adjacent output values can reverse only the pair (a, b).
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hs, Fin.lt_def,
        TauCeti.BraidGroup.val_transposition_apply, TauCeti.BraidGroup.val_transposition_apply]
      change (d x : Nat) < (d y : Nat) at hlt
      simp only [not_and, Fin.ext_iff, a, b, TauCeti.BraidGroup.val_strand,
        TauCeti.BraidGroup.val_strandSucc] at hpair
      split_ifs <;> omega
    · rw [hs, TauCeti.BraidGroup.transposition_eq_swap]
      exact fun h => hab.ne (Equiv.swap_mul_eq_iff.mp h)
  · intro hsame
    have huv : u < v := by
      apply lt_of_not_ge
      intro hvu
      obtain heq | hlt := hvu.eq_or_lt
      · exact hab.ne (hda.symm.trans ((congrArg d heq).symm.trans hdb))
      · have h := hmono v u hlt hsame.symm
        rw [hda, hdb] at h
        exact hab.not_gt h
    have hsucc : (u : Nat) + 1 = (v : Nat) := by
      by_contra hgap
      have hvBound := v.isLt
      change (u : Nat) < (v : Nat) at huv
      let z : Fin m := ⟨(u : Nat) + 1, by omega⟩
      have huz : u < z := Fin.lt_def.mpr (Nat.lt_succ_self _)
      have hzv : z < v := Fin.lt_def.mpr (by change (u : Nat) + 1 < (v : Nat); omega)
      change ((u : Nat) < r ↔ (v : Nat) < r) at hsame
      have huzPart : samePart u z := by
        change ((u : Nat) < r ↔ (u : Nat) + 1 < r)
        omega
      have hzvPart : samePart z v := huzPart.symm.trans hsame
      have hlo := hmono u z huz huzPart
      have hhi := hmono z v hzv hzvPart
      rw [hda] at hlo
      rw [hdb] at hhi
      change (i : Nat) < (d z : Nat) at hlo
      change (d z : Nat) < (i : Nat) + 1 at hhi
      omega
    let j : Fin (m - 1) := ⟨u, by have := v.isLt; omega⟩
    have hju : TauCeti.BraidGroup.strand j = u := Fin.ext rfl
    have hjv : TauCeti.BraidGroup.strandSucc j = v := Fin.ext hsucc
    have hj : j ∈ J := by
      change samePart (TauCeti.BraidGroup.strand j) (TauCeti.BraidGroup.strandSucc j)
      rw [hju, hjv]
      exact hsame
    have hleft : d (TauCeti.BraidGroup.strand j) = a := hju ▸ hda
    have hright : d (TauCeti.BraidGroup.strandSucc j) = b := hjv ▸ hdb
    have hmul : s * d = d * cs.simple j := by
      change s * d = d * (TauCeti.permCoxeterSystem m).simple j
      rw [hs, TauCeti.permCoxeterSystem_simple,
        TauCeti.BraidGroup.transposition_eq_swap, TauCeti.BraidGroup.transposition_eq_swap,
        Equiv.mul_swap_eq_swap_mul, hleft, hright]
    -- Alphabeta Math, “Parabolic minimal representatives and length additivity”,
    -- step 1.2 analyzes how a right adjacent swap changes the inversion number.
    -- Use the native right-descent test and one-step length formula here.
    have hlen : cs.length (d * cs.simple j) = cs.length d + 1 := by
      apply cs.not_isRightDescent_iff.mp
      change ¬ (TauCeti.permCoxeterSystem m).IsRightDescent d j
      rw [TauCeti.isRightDescent_permCoxeterSystem_iff, hleft, hright]
      exact hab.not_gt
    exact ⟨j, hj, hleft, hright, hmul, congrArg cs.length hmul, hlen⟩)

#print axioms RightCosetShuffleDichotomy
