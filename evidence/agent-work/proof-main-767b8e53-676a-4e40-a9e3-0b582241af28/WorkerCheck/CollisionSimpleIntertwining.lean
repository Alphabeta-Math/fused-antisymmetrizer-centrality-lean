import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.TypeACoxeterPresentationAndLength

set_option maxHeartbeats 2000000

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

theorem CollisionSimpleIntertwining : (
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if Fin.val x < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let S := TauCeti.fiberSubgroup (fun x : Fin m =>
      if Fin.val x < r then (Option.none : Option (Fin m)) else Option.some x)
    let cs := TauCeti.permCoxeterSystem m
    let length := CoxeterSystem.length cs
    ∀ (α : {α : Fin r → Nat // (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}),
      let selected := fun i : Fin r =>
        Finset.filter (fun x => Fin.val (blockCoordinates x).2 < Subtype.val α i) (B i)
      ∀ (d : W),
        (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) →
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected i ∧
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected i) →
        ∀ (i : Fin r), 2 ≤ Subtype.val α i →
          ∃ (u v : Fin (m - 1)),
            let x := TauCeti.BraidGroup.strand u
            let y := TauCeti.BraidGroup.strandSucc u
            let s := CoxeterSystem.simple cs u
            let t := CoxeterSystem.simple cs v
            x ∈ selected i ∧ y ∈ selected i ∧
            d (TauCeti.BraidGroup.strand v) = x ∧
            d (TauCeti.BraidGroup.strandSucc v) = y ∧
            s ∈ P ∧ t ∈ S ∧ s * d = d * t ∧
            length (s * d) = length s + length d ∧
            length (d * t) = length d + length t
) :=
(by
  classical
  intro N r _hr k _hk m W blockCoordinates block part B A P S cs length
    α selected d hdMono hdCells i hi
  -- Section 4, Lemma 4.1 chooses consecutive selected entries. Use the
  -- two entries with local coordinates 0 and 1, which exist since α_i ≥ 2.
  have hiBound : α.val i ≤ k i := α.property.1 i
  let a₀ : Fin (k i) := ⟨0, by omega⟩
  let a₁ : Fin (k i) := ⟨1, by omega⟩
  let x : Fin m := finSigmaFinEquiv (n := k) ⟨i, a₀⟩
  let y : Fin m := finSigmaFinEquiv (n := k) ⟨i, a₁⟩
  have hselected (a : Fin (k i)) (ha : a.val < α.val i) :
      finSigmaFinEquiv (n := k) ⟨i, a⟩ ∈ selected i := by
    let z : Fin m := finSigmaFinEquiv (n := k) ⟨i, a⟩
    have hcoord : blockCoordinates z = ⟨i, a⟩ := Equiv.symm_apply_apply _ _
    change z ∈ selected i
    simp only [selected, B, Finset.mem_filter, Finset.mem_univ, true_and, block, hcoord]
    rw [hcoord]
    exact ha
  have hx : x ∈ selected i := hselected a₀ (by change 0 < α.val i; omega)
  have hy : y ∈ selected i := hselected a₁ (by change 1 < α.val i; omega)
  have hxy : x.val + 1 = y.val := by
    simp only [x, y, finSigmaFinEquiv_apply]
    rfl
  have hxyLt : x < y := Fin.lt_def.mpr (by omega)

  -- The first-cell equality supplied by the double-coset route makes each
  -- selected entry an image from the first interval. Use precisely that
  -- equality and its increasing restriction, as assumed by this endpoint.
  have hpreimage (z : Fin m) (hz : z ∈ selected i) :
      ∃ p ∈ A 0, d p = z := by
    rw [← (hdCells i).1] at hz
    exact Finset.mem_map.mp (Finset.mem_inter.mp hz).2
  obtain ⟨p, hp, hdp⟩ := hpreimage x hx
  obtain ⟨q, hq, hdq⟩ := hpreimage y hy
  have hcut (z : Fin m) : z ∈ A 0 ↔ z.val < r := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, part]
    by_cases hz : z.val < r <;> simp [hz]
  have hqCut : q.val < r := (hcut q).mp hq
  have hpq : p < q := by
    apply lt_of_not_ge
    intro hqp
    rcases hqp.eq_or_lt with heq | hlt
    · exact hxyLt.ne (hdp.symm.trans ((congrArg (fun z => d z) heq).symm.trans hdq))
    · have h := hdMono 0 hq hp hlt
      rw [hdq, hdp] at h
      exact hxyLt.not_gt h
  have hpqSucc : p.val + 1 = q.val := by
    by_contra hgap
    have hpqVal : p.val < q.val := Fin.lt_def.mp hpq
    let z : Fin m := ⟨p.val + 1, by have := q.isLt; omega⟩
    have hzCut : z.val < r := by change p.val + 1 < r; omega
    have hz : z ∈ A 0 := (hcut z).mpr hzCut
    have hpz : p < z := Fin.lt_def.mpr (Nat.lt_succ_self _)
    have hzq : z < q := Fin.lt_def.mpr (by change p.val + 1 < q.val; omega)
    have hlo := hdMono 0 hp hz hpz
    have hhi := hdMono 0 hz hq hzq
    rw [hdp] at hlo
    rw [hdq] at hhi
    change x.val < (d z).val at hlo
    change (d z).val < y.val at hhi
    omega

  have huBound : x.val < m - 1 := by have := y.isLt; omega
  have hvBound : p.val < m - 1 := by have := q.isLt; omega
  let u : Fin (m - 1) := ⟨x.val, huBound⟩
  let v : Fin (m - 1) := ⟨p.val, hvBound⟩
  have hu : TauCeti.BraidGroup.strand u = x := Fin.ext rfl
  have huSucc : TauCeti.BraidGroup.strandSucc u = y := Fin.ext hxy
  have hv : TauCeti.BraidGroup.strand v = p := Fin.ext rfl
  have hvSucc : TauCeti.BraidGroup.strandSucc v = q := Fin.ext hpqSucc
  have hvInitial : (TauCeti.BraidGroup.strandSucc v).val < r := by
    rw [hvSucc]
    exact hqCut
  have hs : cs.simple u ∈ P := by
    change (TauCeti.permCoxeterSystem m).simple u ∈ TauCeti.fiberSubgroup block
    rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap, hu, huSucc]
    have hxBlock : block x = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hyBlock : block y = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    exact TauCeti.swap_mem_fiberSubgroup (hxBlock.trans hyBlock.symm)
  have ht : cs.simple v ∈ S := (collisionSimple_mem_initialFiber_iff v).mpr hvInitial
  have hmul : cs.simple u * d = d * cs.simple v := by
    change (TauCeti.permCoxeterSystem m).simple u * d =
      d * (TauCeti.permCoxeterSystem m).simple v
    rw [TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple,
      TauCeti.BraidGroup.transposition_eq_swap, TauCeti.BraidGroup.transposition_eq_swap,
      Equiv.mul_swap_eq_swap_mul, hu, huSucc, hv, hvSucc, hdp, hdq]

  -- Use Alphabeta Math's type-A adjacent-swap inversion argument (step 1.2
  -- in “Parabolic minimal representatives and length additivity”). The
  -- native right-descent criterion packages the inversion calculation.
  -- We work directly in the permutation Coxeter system, so the presentation
  -- isomorphism in TypeACoxeterPresentationAndLength needs no transport.
  -- The left equality then follows by the swap identity and both simples
  -- having length one, so a separate left inversion count is unnecessary.
  have hAsc : ¬ cs.IsRightDescent d v := by
    change ¬ (TauCeti.permCoxeterSystem m).IsRightDescent d v
    rw [TauCeti.isRightDescent_permCoxeterSystem_iff, hv, hvSucc, hdp, hdq]
    exact hxyLt.not_gt
  have hRight : length (d * cs.simple v) = length d + 1 :=
    cs.not_isRightDescent_iff.mp hAsc
  have hSimple (j : Fin (m - 1)) : length (cs.simple j) = 1 := cs.length_simple j
  have hLeft : length (cs.simple u * d) = length (cs.simple u) + length d := by
    rw [hmul, hRight, hSimple]
    exact Nat.add_comm (length d) 1
  refine ⟨u, v, hu ▸ hx, huSucc ▸ hy, ?_, ?_, hs, ht, hmul, hLeft, ?_⟩
  · rw [hu, hv, hdp]
  · rw [huSucc, hvSucc, hdq]
  · rw [hSimple]
    exact hRight)
