namespace FusedAntisymmetrizerWord

open TauCeti TauCeti.BraidGroup

private def interval (m a b : Nat) : List (Fin (m - 1)) :=
  (List.finRange (m - 1)).reverse.filter (fun j => decide (a ≤ j.val ∧ j.val < b))

private theorem mem_interval {m a b : Nat} {j : Fin (m - 1)} :
    j ∈ interval m a b ↔ a ≤ j.val ∧ j.val < b := by
  simp [interval]

private theorem interval_eq_nil (m a : Nat) : interval m a a = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  exact (not_lt_of_ge (mem_interval.mp hj).1) (mem_interval.mp hj).2

private theorem interval_snoc {m a b : Nat} (hab : a < b) (hbm : b < m) :
    interval m a b = interval m (a + 1) b ++ [⟨a, by omega⟩] := by
  let j : Fin (m - 1) := ⟨a, by omega⟩
  suffices interval m a b = interval m (a + 1) b ++ [j] by exact this
  have descending (c : Nat) : (interval m c b).Pairwise (fun x y => y < x) := by
    apply List.Pairwise.filter
    rw [List.pairwise_reverse, List.pairwise_iff_getElem]
    intro i k hi hk hik
    simpa only [List.getElem_finRange, Fin.lt_def, Fin.val_cast] using hik
  have hs : (interval m (a + 1) b ++ [j]).Pairwise (fun x y => y < x) := by
    refine List.pairwise_append.mpr ⟨descending _, by simp, ?_⟩
    intro x hx y hy
    have hx' := (mem_interval.mp hx).1
    have h := List.mem_singleton.mp hy
    subst y
    exact Fin.lt_def.mpr (show a < x.val by omega)
  apply List.Perm.eq_of_pairwise (le := fun (x y : Fin (m - 1)) => y < x)
    (fun _ _ _ _ h h' => (lt_asymm h h').elim) (descending _) hs
  have nodup (l : List (Fin (m - 1))) (h : l.Pairwise (fun x y => y < x)) : l.Nodup :=
    h.imp fun hxy => (ne_of_lt hxy).symm
  apply (List.perm_ext_iff_of_nodup (nodup _ (descending _)) (nodup _ hs)).mpr
  intro x
  simp only [List.mem_append, List.mem_singleton, mem_interval, Fin.ext_iff]
  change a ≤ x.val ∧ x.val < b ↔ (a + 1 ≤ x.val ∧ x.val < b) ∨ x.val = a
  omega

-- Alphabeta Math's parabolic-minimum proof, step 1.2, compares a
-- type-A adjacent swap with a change of one inversion. The native
-- right-descent criterion and length formula give this step. The
-- interval induction identifies the ascending pair at each crossing.
-- https://alphabetamath.cc/item/thm-hh-parabolic-minimal-representatives-and-length-additivity
private theorem interval_action {m a b : Nat} (hab : a ≤ b) (hbm : b < m)
    (σ : Equiv.Perm (Fin m))
    (hmono : StrictMonoOn σ {x | a ≤ (x : Fin m).val}) :
    (∀ x : Fin m,
      ((permCoxeterSystem m).wordProd (interval m a b) x).val =
        if x.val = a then b
        else if a < x.val ∧ x.val ≤ b then x.val - 1 else x.val) ∧
    (permCoxeterSystem m).length (σ * (permCoxeterSystem m).wordProd (interval m a b)) =
      (permCoxeterSystem m).length σ + (interval m a b).length := by
  induction hd : b - a generalizing a with
  | zero =>
    have heq : a = b := by omega
    subst a
    rw [interval_eq_nil, CoxeterSystem.wordProd_nil]
    constructor
    · intro x
      simp only [Equiv.Perm.one_apply]
      split_ifs <;> omega
    · simp
  | succ d ih =>
    -- Keeping the Coxeter word product lets us use its append and
    -- singleton laws and apply the native simple-reflection formula locally.
    let cs := permCoxeterSystem m
    let j : Fin (m - 1) := ⟨a, by omega⟩
    let v := cs.wordProd (interval m (a + 1) b)
    obtain ⟨ha, hl⟩ := ih (a := a + 1) (by omega)
      (hmono.mono (fun x hx => show a ≤ x.val from Nat.le_trans (Nat.le_succ a) hx))
      (by omega)
    have hw : interval m a b = interval m (a + 1) b ++ [j] :=
      interval_snoc (by omega) hbm
    rw [hw, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton]
    change (∀ x : Fin m, ((v * cs.simple j) x).val = _) ∧
      cs.length (σ * (v * cs.simple j)) = _
    have hs : cs.simple j = transposition j := permCoxeterSystem_simple j
    have hfirst (x : Fin m) (hx : x.val = a) : (v x).val = a := by
      rw [ha]
      split_ifs <;> omega
    have hnext (x : Fin m) (hx : x.val = a + 1) : (v x).val = b := by
      rw [ha, ite_eq_left hx]
    constructor
    · intro x
      rw [hs, Equiv.Perm.mul_apply]
      have ht := val_transposition_apply j x
      change ((transposition j) x).val = _ at ht
      by_cases hx : x.val = a
      · have ht' : ((transposition j) x).val = a + 1 := by simpa [j, hx] using ht
        rw [ite_eq_left hx, hnext _ ht']
      · rw [ite_eq_right hx]
        by_cases hx' : x.val = a + 1
        · have ht' : ((transposition j) x).val = a := by simpa [j, hx, hx'] using ht
          rw [hfirst _ ht', ite_eq_left (by omega)]
          omega
        · have ht' : transposition j x = x :=
            Fin.ext (by simpa [j, hx, hx'] using ht)
          rw [ht', ha, ite_eq_right hx']
          split_ifs <;> omega
    · have hv₀ : (v (strand j)).val = a := hfirst _ (val_strand j)
      have hv₁ : (v (strandSucc j)).val = b := hnext _ (val_strandSucc j)
      have hasc : (σ * v) (strand j) < (σ * v) (strandSucc j) := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        exact hmono (show a ≤ (v (strand j)).val by omega)
          (show a ≤ (v (strandSucc j)).val by omega) (Fin.lt_def.mpr (by omega))
      have hnot : ¬ cs.IsRightDescent (σ * v) j :=
        fun h => (not_lt_of_ge hasc.le) (isRightDescent_permCoxeterSystem_iff.mp h)
      have hadd : cs.length ((σ * v) * cs.simple j) = cs.length (σ * v) + 1 := by
        exact cs.not_isRightDescent_iff.mp hnot
      rw [← mul_assoc, hadd, hl, List.length_append, List.length_singleton, Nat.add_assoc]

private theorem blockStartShuffle_properties {m r : Nat} (b : Fin r → Nat)
    (hb : StrictMono b) (hlo : ∀ i : Fin r, i.val ≤ b i) (hhi : ∀ i, b i < m) :
    let word := (List.finRange r).flatMap (fun i => interval m i.val (b i))
    let γ := (permCoxeterSystem m).wordProd word
    (∀ (x : Fin m) (hx : x.val < r), (γ x).val = b ⟨x.val, hx⟩) ∧
    StrictMonoOn γ {x : Fin m | r ≤ x.val} ∧
    (permCoxeterSystem m).IsReduced word := by
  dsimp only
  let cs := permCoxeterSystem m
  let stages := List.finRange r
  let step := fun i : Fin r => interval m i.val (b i)
  let partialWord := fun t : Nat => (stages.take t).flatMap step
  -- Full quantum relative-norm proof, step 2, identifies the collision-free
  -- target row. Equation (5) additionally spells its representative. After
  -- t intervals the chosen starts are in place and the remaining order is
  -- preserved. The tail to the right of every chosen start is still fixed.
  have inv (t : Nat) (ht : t ≤ r) :
      let σ := cs.wordProd (partialWord t)
      (∀ (x : Fin m) (hx : x.val < r), x.val < t → (σ x).val = b ⟨x.val, hx⟩) ∧
      StrictMonoOn σ {x : Fin m | t ≤ x.val} ∧
      (∀ x : Fin m, (∀ i : Fin r, i.val < t → b i < x.val) → σ x = x) ∧
      cs.IsReduced (partialWord t) := by
    induction t with
    | zero =>
      simp [partialWord, CoxeterSystem.IsReduced, cs, StrictMonoOn]
    | succ t ih =>
      have htr : t < r := by omega
      let i : Fin r := ⟨t, htr⟩
      let σ := cs.wordProd (partialWord t)
      let τ := cs.wordProd (step i)
      obtain ⟨hp, hmono, hfix, hred⟩ := ih (by omega)
      have hget : stages[t]'(by simpa [stages] using htr) = i := Fin.ext (by simp [stages, i])
      have hprefix : partialWord (t + 1) = partialWord t ++ step i := by
        change (stages.take (t + 1)).flatMap step = _
        rw [List.take_succ_eq_append_getElem (by simpa [stages] using htr), hget]
        simp [partialWord]
      obtain ⟨ha, hl⟩ := interval_action (hlo i) (hhi i) σ hmono
      have hτ (x : Fin m) : (τ x).val =
          if x.val = t then b i
          else if t < x.val ∧ x.val ≤ b i then x.val - 1 else x.val := ha x
      have hfixedAtStart (x : Fin m) (hx : x.val = b i) : σ x = x := by
        apply hfix
        intro j hj
        rw [hx]
        exact hb (show j < i from hj)
      dsimp only
      rw [hprefix, CoxeterSystem.wordProd_append]
      change (∀ (x : Fin m) (hx : x.val < r), x.val < t + 1 →
        ((σ * τ) x).val = b ⟨x.val, hx⟩) ∧
        StrictMonoOn (σ * τ) {x : Fin m | t + 1 ≤ x.val} ∧
        (∀ x : Fin m, (∀ j : Fin r, j.val < t + 1 → b j < x.val) → (σ * τ) x = x) ∧
        cs.IsReduced (partialWord t ++ step i)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx hxt
        rw [Equiv.Perm.mul_apply]
        by_cases he : x.val = t
        · have hτx : (τ x).val = b i := by simp only [hτ, ite_eq_left he]
          rw [hfixedAtStart _ hτx, hτx]
          exact congrArg b (Fin.ext he.symm)
        · have hτx : τ x = x := by
            apply Fin.ext
            rw [hτ, ite_eq_right he, ite_eq_right (by omega)]
          rw [hτx]
          exact hp x hx (by omega)
      · intro x hx y hy hxy
        change t + 1 ≤ x.val at hx
        change t + 1 ≤ y.val at hy
        change x.val < y.val at hxy
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        have hx' := hτ x
        have hy' := hτ y
        rw [ite_eq_right (by omega)] at hx' hy'
        apply hmono
        · change t ≤ (τ x).val
          split_ifs at hx' <;> omega
        · change t ≤ (τ y).val
          split_ifs at hy' <;> omega
        · change (τ x).val < (τ y).val
          split_ifs at hx' hy' <;> omega
      · intro x hx
        have hbx := hx i (Nat.lt_succ_self t)
        have hit : t ≤ b i := hlo i
        have hτx : τ x = x := by
          apply Fin.ext
          rw [hτ, ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [Equiv.Perm.mul_apply, hτx]
        exact hfix x fun j hj => hx j (by omega)
      · rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, List.length_append]
        rw [show cs.length (σ * τ) = cs.length σ + (step i).length from hl, hred.eq]
  have hf : partialWord r = stages.flatMap step := by
    change (stages.take r).flatMap step = _
    rw [List.take_of_length_le (by simp [stages])]
  obtain ⟨hp, hm, _, hl⟩ := inv r le_rfl
  rw [hf] at hp hm hl
  exact ⟨fun x hx => hp x hx hx, hm, hl⟩

private theorem eq_of_prefix_eq_of_strictMonoOn_suffix {m r : Nat} {σ τ : Equiv.Perm (Fin m)}
    (hp : ∀ x : Fin m, x.val < r → σ x = τ x)
    (hσ : StrictMonoOn σ {x : Fin m | r ≤ x.val})
    (hτ : StrictMonoOn τ {x : Fin m | r ≤ x.val}) : σ = τ := by
  have h₀ (x : Fin m) (hx : x.val < r) : τ.symm (σ x) = x := by
    rw [hp x hx, τ.symm_apply_apply]
  have h₁ (x : Fin m) (hx : r ≤ x.val) : r ≤ (τ.symm (σ x)).val := by
    by_contra! h
    have he := hp _ h
    rw [τ.apply_symm_apply] at he
    exact (not_lt_of_ge hx) ((σ.injective he) ▸ h)
  have hmono : StrictMono (fun x => τ.symm (σ x)) := by
    intro x y hxy
    change τ.symm (σ x) < τ.symm (σ y)
    by_cases hy : y.val < r
    · rw [h₀ y hy, h₀ x ((Fin.lt_def.mp hxy).trans hy)]
      exact hxy
    · have hyr : r ≤ y.val := Nat.le_of_not_gt hy
      by_cases hx : x.val < r
      · rw [h₀ x hx]
        exact Fin.lt_def.mpr (hx.trans_le (h₁ y hyr))
      · have hxr : r ≤ x.val := Nat.le_of_not_gt hx
        by_contra! hle
        have h := hτ.monotoneOn (h₁ y hyr) (h₁ x hxr) hle
        rw [τ.apply_symm_apply, τ.apply_symm_apply] at h
        exact (not_le_of_gt (hσ hxr hyr hxy)) h
  apply Equiv.ext
  intro x
  have hx := congrFun hmono.eq_id x
  exact τ.symm_apply_eq.mp hx

/-- The word of manuscript Eq. (5) spells the block-start shuffle and
is reduced. Its conclusion is an equality of permutations. -/
theorem wordProd_blockStartShuffle {r : Nat} (k : Fin r → Nat) (hk : ∀ i, 0 < k i)
    (γ : Equiv.Perm (Fin (Finset.sum Finset.univ k)))
    (hfirst : ∀ (x : Fin (Finset.sum Finset.univ k)) (hx : x.val < r),
      γ x = finSigmaFinEquiv (n := k) ⟨⟨x.val, hx⟩, ⟨0, hk ⟨x.val, hx⟩⟩⟩)
    (htail : StrictMonoOn γ {x | r ≤ x.val}) :
    let m := Finset.sum Finset.univ k
    let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
    let word : List (Fin (m - 1)) :=
      (List.finRange r).flatMap (fun i : Fin r =>
        (List.finRange (m - 1)).reverse.filter
          (fun j => decide (i.val ≤ j.val ∧ j.val < b i)))
    (permCoxeterSystem m).wordProd word = γ ∧ (permCoxeterSystem m).IsReduced word := by
  intro m b word
  let first := fun i : Fin r => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
  have hstart (i : Fin r) : (first i).val = b i := by
    change (finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩).val = Finset.sum (Finset.Iio i) k
    rw [finSigmaFinEquiv_apply]
    change (∑ j : Fin i.val, k ((Fin.castLEEmb i.isLt.le) j)) + 0 = _
    rw [add_zero, ← Finset.sum_map]
    congr 1
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · rintro ⟨x, rfl⟩
      exact Fin.lt_def.mpr x.isLt
    · intro hj
      exact ⟨⟨j.val, Fin.lt_def.mp hj⟩, Fin.ext rfl⟩
  have hlo (i : Fin r) : i.val ≤ b i := calc
    i.val = Finset.sum (Finset.Iio i) (fun _ => (1 : Nat)) := by simp
    _ ≤ b i := Finset.sum_le_sum (fun j _ => hk j)
  have hhi (i : Fin r) : b i < m := (hstart i) ▸ (first i).isLt
  have hb : StrictMono b := by
    intro i j hij
    rw [← hstart, ← hstart]
    exact Fin.lt_def.mp (TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff.mpr (.inl hij))
  let γw := (permCoxeterSystem m).wordProd word
  obtain ⟨hvals, hmono, hred⟩ : (∀ (x : Fin m) (hx : x.val < r),
      (γw x).val = b ⟨x.val, hx⟩) ∧ StrictMonoOn γw {x | r ≤ x.val} ∧
      (permCoxeterSystem m).IsReduced word := blockStartShuffle_properties b hb hlo hhi
  have hagree (x : Fin m) (hx : x.val < r) : γw x = γ x := by
    apply Fin.ext
    rw [hvals x hx, hfirst x hx]
    exact (hstart ⟨x.val, hx⟩).symm
  exact ⟨eq_of_prefix_eq_of_strictMonoOn_suffix hagree hmono htail, hred⟩

private theorem initialParabolic_length_le {m r : Nat} (w : Equiv.Perm (Fin m))
    (hw : w ∈ (permCoxeterSystem m).parabolic {j | (strandSucc j).val < r}) :
    (permCoxeterSystem m).length w ≤ r * (r - 1) / 2 := by
  classical
  let cs := permCoxeterSystem m
  let I : Set (Fin (m - 1)) := {j | (strandSucc j).val < r}
  have hfix (x : Fin m) (hx : r ≤ x.val) : w x = x := by
    obtain ⟨word, hword, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
    clear hw
    change ∀ j ∈ word, j ∈ I at hword
    induction word with
    | nil => rw [cs.wordProd_nil, Equiv.Perm.one_apply]
    | cons j tail ih =>
      have hj := hword j (List.mem_cons_self ..)
      change (strandSucc j).val < r at hj
      rw [val_strandSucc] at hj
      rw [cs.wordProd_cons, Equiv.Perm.mul_apply,
        ih (fun l hl => hword l (List.mem_cons_of_mem j hl))]
      change (permCoxeterSystem m).simple j x = x
      rw [permCoxeterSystem_simple]
      apply Fin.ext
      rw [val_transposition_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
  let initial : Finset (Fin m) := Finset.univ.filter (fun x => x.val < r)
  have hinitial : initial.card ≤ r := by
    change (Finset.univ.filter (fun x : Fin m => x.val < r)).card ≤ r
    rw [Fin.card_filter_val_lt]
    exact min_le_right _ _
  rw [permCoxeterSystem_length_eq_card_inversion, ← Nat.choose_two_right]
  refine (Finset.card_le_card (t := (initial.product initial).filter (fun p => p.1 < p.2)) ?_).trans ?_
  · intro p hp
    obtain ⟨hlt, hinv⟩ := (Finset.mem_filter.mp hp).2
    have hsecond : p.2.val < r := by
      by_contra! h
      rw [hfix p.2 h] at hinv
      have hinitial' : (w p.1).val < r := by
        by_contra! h'
        have := w.injective (hfix (w p.1) h')
        rw [this] at hinv
        exact lt_asymm hlt hinv
      exact (not_lt_of_ge h) ((Fin.lt_def.mp hinv).trans hinitial')
    have hfirst := (Fin.lt_def.mp hlt).trans hsecond
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨by simp [initial, hfirst], by simp [initial, hsecond]⟩, hlt⟩
  · exact (Finset.card_product_filter_lt (s := initial)).le.trans
      (Nat.choose_le_choose 2 hinitial)

end FusedAntisymmetrizerWord
