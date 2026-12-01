/-- The simple generators of the initial symmetric subgroup are precisely those whose
upper strand is strictly below the cut. The forward implication gives the generator
index bound for applying the sign eigenrelation in Mackey collision cancellation. -/
theorem collisionSimple_mem_initialFiber_iff {m r : Nat} (v : Fin (m - 1)) :
    (TauCeti.permCoxeterSystem m).simple v ∈
        TauCeti.fiberSubgroup (fun z : Fin m =>
          if z.val < r then (none : Option (Fin m)) else some z) ↔
      (TauCeti.BraidGroup.strandSucc v).val < r := by
  let a := TauCeti.BraidGroup.strand v
  let b := TauCeti.BraidGroup.strandSucc v
  let color := fun z : Fin m => if z.val < r then (none : Option (Fin m)) else some z
  change (TauCeti.permCoxeterSystem m).simple v ∈ TauCeti.fiberSubgroup color ↔ b.val < r
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
  change Equiv.swap a b ∈ TauCeti.fiberSubgroup color ↔ b.val < r
  have hab : a.val < b.val := Nat.lt_succ_self v.val
  constructor
  · intro h
    have hc := TauCeti.mem_fiberSubgroup.mp h a
    rw [Equiv.swap_apply_left] at hc
    by_contra hb
    by_cases ha : a.val < r
    · simp [color, ha, hb] at hc
    · have hab' : b = a := by simpa [color, ha, hb] using hc
      exact (ne_of_gt hab) (congrArg Fin.val hab')
  · intro hb
    have ha := hab.trans hb
    exact TauCeti.swap_mem_fiberSubgroup (show color a = color b by simp [color, ha, hb])
