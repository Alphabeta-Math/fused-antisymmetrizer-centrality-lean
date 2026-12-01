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
