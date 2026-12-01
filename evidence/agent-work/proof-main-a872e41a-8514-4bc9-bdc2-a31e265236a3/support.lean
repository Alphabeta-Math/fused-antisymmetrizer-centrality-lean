private theorem exactCompression_shuffleEq {r m : Nat} (hrm : r ≤ m)
    (g d : Equiv.Perm (Fin m))
    (hFirst : ∀ x : Fin m, x.val < r → g x = d x)
    (hBefore : StrictMonoOn d {x : Fin m | x.val < r})
    (hgAfter : StrictMonoOn g {x : Fin m | r ≤ x.val})
    (hdAfter : StrictMonoOn d {x : Fin m | r ≤ x.val}) :
    g = d := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have before : StrictMono (fun i : Fin r => d (Fin.castAdd l i)) :=
    fun i j hij => hBefore i.isLt j.isLt hij
  have after (w : Equiv.Perm (Fin (r + l)))
      (hw : StrictMonoOn w {x : Fin (r + l) | r ≤ x.val}) :
      StrictMono (fun j : Fin l => w (Fin.natAdd r j)) :=
    fun i j hij => hw (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (Nat.add_lt_add_left hij r)
  have hgBefore : StrictMono (fun i : Fin r => g (Fin.castAdd l i)) := by
    intro i j hij
    change g (Fin.castAdd l i) < g (Fin.castAdd l j)
    rw [hFirst (Fin.castAdd l i) i.isLt, hFirst (Fin.castAdd l j) j.isLt]
    exact before hij
  -- The checked TauCeti shuffle declarations apply with tail size l,
  -- including l = 0. First-point agreement gives the inverse-part test.
  apply TauCeti.eq_of_isMinimalCosetRep_blockParabolicSet
    (TauCeti.isMinimalCosetRep_blockParabolicSet_iff.mpr ⟨hgBefore, after g hgAfter⟩)
    (TauCeti.isMinimalCosetRep_blockParabolicSet_iff.mpr ⟨before, after d hdAfter⟩)
  intro y
  constructor
  · intro hy
    have h := hFirst (g.symm y) hy
    rw [g.apply_symm_apply] at h
    rwa [h, d.symm_apply_apply]
  · intro hy
    have h := hFirst (d.symm y) hy
    rw [d.apply_symm_apply] at h
    rwa [← h, g.symm_apply_apply]
