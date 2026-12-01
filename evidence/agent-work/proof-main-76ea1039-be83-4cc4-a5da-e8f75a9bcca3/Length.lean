
-- An inversion has both positions in one block. Transport the two inequalities
-- through the increasing enumeration of that block and count the fibers.
private theorem length_eq_sum_blocks {r : ℕ} (k : Fin r → ℕ)
    (w : fiberSubgroup (block k)) :
    (permCoxeterSystem (∑ i, k i)).length (w : Equiv.Perm _) =
      ∑ i, (permCoxeterSystem (k i)).length (blockPerms k w i) := by
  classical
  let m := ∑ i, k i
  let σ : Equiv.Perm (Fin m) := w
  let invs := Finset.univ.filter
    (fun p : Fin m × Fin m => p.1 < p.2 ∧ σ p.2 < σ p.1)
  have hcard : invs.card =
      ∑ i : Fin r, (invs.filter fun p => block k p.1 = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [permCoxeterSystem_length_eq_card_inversion]
  change invs.card = _
  rw [hcard]
  apply Finset.sum_congr rfl
  intro i _
  rw [permCoxeterSystem_length_eq_card_inversion]
  symm
  let e := blockPoint k i
  have hinv (a b : Fin (k i)) :
      a < b ∧ blockPerms k w i b < blockPerms k w i a ↔
        (e a).1 < (e b).1 ∧ σ (e b).1 < σ (e a).1 := by
    rw [← blockPoint_lt k i a b,
      ← blockPoint_lt k i (blockPerms k w i b) (blockPerms k w i a),
      blockPerms_apply, blockPerms_apply]
  refine Finset.card_bij (fun p _ => ((e p.1).1, (e p.2).1)) ?_ ?_ ?_
  · intro p hp
    have h := hinv p.1 p.2 |>.mp (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, (e p.1).2⟩
  · intro p _ q _ hpq
    exact Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst hpq)))
      (e.injective (Subtype.ext (congrArg Prod.snd hpq)))
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hmem, hx⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hlt, hrev⟩ := (Finset.mem_filter.mp hmem).2
    have hle := block_monotone k hrev.le
    have hw := mem_fiberSubgroup.mp w.2
    change block k ((w : Equiv.Perm _) y) ≤ block k ((w : Equiv.Perm _) x) at hle
    rw [hw y, hw x] at hle
    have hy : block k y = i := (le_antisymm (block_monotone k hlt.le) hle).symm.trans hx
    let a := e.symm ⟨x, hx⟩
    let b := e.symm ⟨y, hy⟩
    have ha : (e a).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hb : (e b).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    have hw' : (e a).1 < (e b).1 ∧ σ (e b).1 < σ (e a).1 := by
      rw [ha, hb]
      exact ⟨hlt, hrev⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinv a b).mpr hw'⟩,
      Prod.ext ha hb⟩

-- The product of the one-block Poincaré sums is the scalar in Eq. (3).
private theorem block_poincare {R : Type*} [CommSemiring R] {r : ℕ} (k : Fin r → ℕ)
    [Fintype (fiberSubgroup (block k))] (x : R) :
    (∑ w : fiberSubgroup (block k), x ^ (permCoxeterSystem (∑ i, k i)).length
      (w : Equiv.Perm _)) =
      ∏ i, ∏ j ∈ Finset.range (k i), ∑ a ∈ Finset.range (j + 1), x ^ a := by
  classical
  simp_rw [length_eq_sum_blocks k, ← Finset.prod_pow_eq_pow_sum]
  rw [(blockPerms k).toEquiv.sum_comp
    (fun w => ∏ i, x ^ (permCoxeterSystem (k i)).length (w i)), ← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [sum_pow_permCoxeterSystem_length]
  have hrange : Finset.Icc 1 (k i) = Finset.Ico 1 (k i + 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  rw [hrange, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]
