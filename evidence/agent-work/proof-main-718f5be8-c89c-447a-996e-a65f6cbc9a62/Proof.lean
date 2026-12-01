by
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
    exact ⟨j, hj, hleft, hright, hmul, congrArg cs.length hmul, hlen⟩
