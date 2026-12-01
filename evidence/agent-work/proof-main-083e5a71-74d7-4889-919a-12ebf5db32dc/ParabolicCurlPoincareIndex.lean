import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.SurvivingParabolicIntersection
import FusedCentrality.TypeACoxeterPresentationAndLength
import FusedCentrality.ParabolicLengthAdditiveDecomposition

set_option maxHeartbeats 2000000

namespace ParabolicCurlIndexLocal

open TauCeti
open scoped BigOperators

private abbrev Point {r : ℕ} (k : Fin r → ℕ) := Fin (∑ i, k i)
private abbrev flat {r : ℕ} (k : Fin r → ℕ) := finSigmaFinEquiv (n := k)
private abbrev block {r : ℕ} (k : Fin r → ℕ) (x : Point k) := ((flat k).symm x).1
private abbrev pt {r : ℕ} (k : Fin r → ℕ) (i : Fin r) (a : Fin (k i)) := flat k ⟨i, a⟩
private abbrev first {r : ℕ} (k : Fin r → ℕ) (hk : ∀ i, 0 < k i) (i : Fin r) :=
  pt k i ⟨0, hk i⟩
private abbrev P {r : ℕ} (k : Fin r → ℕ) := fiberSubgroup (block k)
private abbrev K {r : ℕ} (k : Fin r → ℕ) (hk : ∀ i, 0 < k i) :=
  P k ⊓ fixingSubgroup (Equiv.Perm (Point k)) (Set.range (first k hk))
private noncomputable abbrev len {r : ℕ} (k : Fin r → ℕ) := (permCoxeterSystem (∑ i, k i)).length

private theorem pt_injective {r : ℕ} (k : Fin r → ℕ) (i : Fin r) :
    Function.Injective (pt k i) := by
  intro a b h
  exact Fin.ext (congrArg
    (fun x : Σ j : Fin r, Fin (k j) => x.2.val) ((flat k).injective h))

private theorem block_pt {r : ℕ} (k : Fin r → ℕ) (i : Fin r) (a : Fin (k i)) :
    block k (pt k i a) = i := by
  simp [block, pt]

private def coord {r : ℕ} (k : Fin r → ℕ) {i : Fin r} (x : Point k)
    (hx : block k x = i) : Fin (k i) :=
  Fin.cast (congrArg k hx) ((flat k).symm x).2

private theorem coord_pt {r : ℕ} (k : Fin r → ℕ) (i : Fin r) (a : Fin (k i)) :
    coord k (pt k i a) (block_pt k i a) = a := by
  apply Fin.ext
  change ((flat k).symm (flat k ⟨i, a⟩)).2.val = a.val
  rw [Equiv.symm_apply_apply]

private theorem pt_coord {r : ℕ} (k : Fin r → ℕ) {i : Fin r}
    (x : Point k) (hx : block k x = i) : pt k i (coord k x hx) = x := by
  obtain ⟨⟨j, a⟩, rfl⟩ := (flat k).surjective x
  have hji : j = i := (block_pt k j a).symm.trans hx
  cases hji
  rw [coord_pt]

private theorem pt_lt {r : ℕ} (k : Fin r → ℕ) (i : Fin r) (a b : Fin (k i)) :
    pt k i a < pt k i b ↔ a < b := by
  rw [pt, pt, finSigmaFinEquiv_lt_finSigmaFinEquiv_iff]
  simp

private theorem block_mono {r : ℕ} (k : Fin r → ℕ) : Monotone (block k) := by
  intro x y hxy
  by_contra! h
  have h' := finSigmaFinEquiv_lt_finSigmaFinEquiv_iff.mpr
    (Or.inl h : ((flat k).symm y).1 < ((flat k).symm x).1 ∨ _)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
  exact hxy.not_gt h'

private theorem preserves {r : ℕ} {k : Fin r → ℕ} (u : P k) (x : Point k) :
    block k (u.val x) = block k x := mem_fiberSubgroup.mp u.property x

private def position {r : ℕ} (k : Fin r → ℕ) (hk : ∀ i, 0 < k i)
    (u : P k) (i : Fin r) : Fin (k i) :=
  coord k (u.val (first k hk i)) ((preserves u _).trans (block_pt k i _))

private theorem pt_position {r : ℕ} (k : Fin r → ℕ) (hk : ∀ i, 0 < k i)
    (u : P k) (i : Fin r) : pt k i (position k hk u i) = u.val (first k hk i) :=
  pt_coord k _ _

private theorem same_position {r : ℕ} {k : Fin r → ℕ} (hk : ∀ i, 0 < k i)
    (u v : P k) : position k hk u = position k hk v ↔ u.val⁻¹ * v.val ∈ K k hk := by
  rw [Subgroup.mem_inf, mem_fixingSubgroup_iff]
  refine ⟨fun h => ⟨mul_mem (inv_mem u.property) v.property, ?_⟩, fun h => ?_⟩
  · rintro _ ⟨i, rfl⟩
    have hi := congrArg (pt k i) (congrFun h i)
    rw [pt_position, pt_position] at hi
    change u.val.symm (v.val (first k hk i)) = first k hk i
    rw [← hi, Equiv.symm_apply_apply]
  · funext i
    have hi := h.2 (first k hk i) ⟨i, rfl⟩
    change u.val.symm (v.val (first k hk i)) = first k hk i at hi
    have he := congrArg u.val hi
    rw [Equiv.apply_symm_apply] at he
    exact pt_injective k i
      ((pt_position k hk u i).trans (he.symm.trans (pt_position k hk v i).symm))

-- The distinguished source point goes to j. The two pointed Fin equivalences
-- match the remaining points in increasing order, including the empty tail.
private def chooseBlock (n : ℕ) (hn : 0 < n) (j : Fin n) : Equiv.Perm (Fin n) := by
  cases n with
  | zero => omega
  | succ n => exact (finSuccEquiv n).trans (finSuccEquiv' j).symm

private theorem chooseBlock_first (n : ℕ) (hn : 0 < n) (j : Fin n) :
    chooseBlock n hn j ⟨0, hn⟩ = j := by
  cases n with
  | zero => omega
  | succ n => simp [chooseBlock]

private theorem chooseBlock_lt (n : ℕ) (hn : 0 < n) (j a b : Fin n)
    (ha : 0 < a.val) (hab : a < b) :
    chooseBlock n hn j a < chooseBlock n hn j b := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr (show a ≠ 0 from Fin.ne_of_gt ha)
    obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_gt (lt_trans ha hab))
    simpa [chooseBlock] using (Fin.strictMono_succAbove j (Fin.succ_lt_succ_iff.mp hab))

private def chosen {r : ℕ} (k : Fin r → ℕ) (hk : ∀ i, 0 < k i)
    (s : ∀ i, Fin (k i)) : P k :=
  ⟨(flat k).symm.trans ((Equiv.sigmaCongrRight (fun i => chooseBlock (k i) (hk i) (s i))).trans
      (flat k)), by
    apply mem_fiberSubgroup.mpr
    intro x
    obtain ⟨⟨i, a⟩, rfl⟩ := (flat k).surjective x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight]
    exact (block_pt k i _).trans (block_pt k i _).symm⟩

private theorem chosen_pt {r : ℕ} {k : Fin r → ℕ} {hk : ∀ i, 0 < k i}
    (s : ∀ i, Fin (k i)) (i : Fin r) (a : Fin (k i)) :
    (chosen k hk s).val (pt k i a) = pt k i (chooseBlock (k i) (hk i) (s i) a) := by
  simp [chosen, pt, Equiv.sigmaCongrRight]

private theorem position_chosen {r : ℕ} {k : Fin r → ℕ} (hk : ∀ i, 0 < k i)
    (s : ∀ i, Fin (k i)) : position k hk (chosen k hk s) = s := by
  funext i
  apply pt_injective k i
  rw [pt_position]
  have h := chosen_pt (hk := hk) s i ⟨0, hk i⟩
  rwa [chooseBlock_first] at h

private def inversions {r : ℕ} {k : Fin r → ℕ}
    (u : P k) : Finset (Point k × Point k) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ u.val p.2 < u.val p.1

private def firstInversions {r : ℕ} {k : Fin r → ℕ} (hk : ∀ i, 0 < k i)
    (u : P k) : Finset (Point k × Point k) :=
  (inversions u).filter fun p => p.1 = first k hk (block k p.1)

private theorem inversion_block {r : ℕ} {k : Fin r → ℕ} (u : P k)
    {x y : Point k} (hxy : x < y) (hu : u.val y < u.val x) : block k y = block k x := by
  have h := block_mono k hu.le
  rw [preserves, preserves] at h
  exact le_antisymm h (block_mono k hxy.le)

-- The reviewed endpoint already lives in the concrete permutation Coxeter
-- system, where the native inversion formula applies directly.
private theorem length_inversions {r : ℕ} {k : Fin r → ℕ} (u : P k) :
    len k u.val = (inversions u).card :=
  permCoxeterSystem_length_eq_card_inversion _

-- Alphabeta Math, “Full quantum relative-norm proof,” step 4 and manuscript
-- §5, Proposition 5.1. For every block-preserving permutation, the inversions
-- whose first entry starts a block are indexed by the positions strictly
-- below the image of that first entry. Use this count as a lower bound for
-- the whole right coset. The ordered complement realizes the lower bound.
private theorem card_firstInversions {r : ℕ} {k : Fin r → ℕ} (hk : ∀ i, 0 < k i)
    (u : P k) : (firstInversions hk u).card = ∑ i, (position k hk u i).val := by
  classical
  let S := Σ i : Fin r, Fin (position k hk u i).val
  let below (a : S) : Fin (k a.1) := ⟨a.2.val, a.2.isLt.trans (position k hk u a.1).isLt⟩
  let f (a : S) : Point k × Point k := (first k hk a.1, u.val.symm (pt k a.1 (below a)))
  have hcard : (Finset.univ : Finset S).card = ∑ i, (position k hk u i).val := by
    rw [Finset.card_univ, Fintype.card_sigma]
    simp
  rw [← hcard]
  symm
  refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
  · intro a _
    let x := first k hk a.1
    let y := u.val.symm (pt k a.1 (below a))
    have hy : block k y = a.1 := by
      rw [← preserves u y]
      change block k (u.val (u.val.symm _)) = _
      rw [Equiv.apply_symm_apply, block_pt]
    have hu : u.val y < u.val x := by
      change u.val (u.val.symm _) < u.val (first k hk a.1)
      rw [Equiv.apply_symm_apply, ← pt_position, pt_lt]
      exact a.2.isLt
    have hxy : x < y := by
      have hcoord : (0 : ℕ) < (coord k y hy).val := by
        by_contra! h
        have hz : coord k y hy = ⟨0, hk a.1⟩ :=
          Fin.ext (Nat.eq_zero_of_le_zero h)
        have he := pt_coord k y hy
        rw [hz] at he
        exact hu.ne (congrArg u.val he).symm
      calc
        x < pt k a.1 (coord k y hy) := (pt_lt _ _ _ _).mpr hcoord
        _ = y := pt_coord k y hy
    have hx : x = first k hk (block k x) := by
      change first k hk a.1 = first k hk (block k (pt k a.1 _))
      rw [block_pt]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hu⟩, hx⟩
  · rintro ⟨i, a⟩ _ ⟨j, b⟩ _ hab
    have hi : i = j := by
      have h := congrArg (fun p => block k p.1) hab
      simpa only [f, first, block_pt] using h
    subst j
    have h := congrArg (fun p => u.val p.2) hab
    change u.val (u.val.symm (pt k i (below ⟨i, a⟩))) =
      u.val (u.val.symm (pt k i (below ⟨i, b⟩))) at h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    have hab' : a = b := Fin.ext (congrArg (fun x : Fin (k i) => x.val) (pt_injective k i h))
    subst b
    rfl
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hm, hx⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hlt, hu⟩ := (Finset.mem_filter.mp hm).2
    let i := block k x
    have hy : block k (u.val y) = i :=
      (preserves u y).trans (inversion_block u hlt hu)
    let t := coord k (u.val y) hy
    have ht : t < position k hk u i := by
      apply (pt_lt k i _ _).mp
      rw [pt_coord, pt_position]
      exact hu.trans_eq (congrArg u.val hx)
    refine ⟨⟨i, ⟨t.val, ht⟩⟩, Finset.mem_univ _, Prod.ext hx.symm ?_⟩
    change u.val.symm (pt k i ⟨t.val, _⟩) = y
    have h : (⟨t.val, (below ⟨i, ⟨t.val, ht⟩⟩).isLt⟩ : Fin (k i)) = t := rfl
    rw [h, pt_coord, Equiv.symm_apply_apply]

private theorem sum_positions_le_length {r : ℕ} {k : Fin r → ℕ}
    (hk : ∀ i, 0 < k i) (u : P k) :
    ∑ i, (position k hk u i).val ≤ len k u.val := by
  rw [length_inversions, ← card_firstInversions hk u]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private theorem length_chosen {r : ℕ} {k : Fin r → ℕ}
    (hk : ∀ i, 0 < k i) (s : ∀ i, Fin (k i)) :
    len k (chosen k hk s).val = ∑ i, (s i).val := by
  classical
  let u := chosen k hk s
  have he : firstInversions hk u = inversions u := by
    refine Finset.Subset.antisymm (Finset.filter_subset _ _) ?_
    rintro ⟨x, y⟩ hxy
    obtain ⟨hlt, hu⟩ := (Finset.mem_filter.mp hxy).2
    let i := block k x
    let a := coord k x (rfl : block k x = i)
    let b := coord k y (inversion_block u hlt hu : block k y = i)
    have hx : pt k i a = x := pt_coord k _ _
    have hy : pt k i b = y := pt_coord k _ _
    have hab : a < b := (pt_lt _ _ _ _).mp (by rwa [hx, hy])
    refine Finset.mem_filter.mpr ⟨hxy, ?_⟩
    change x = first k hk i
    suffices ha : a.val = 0 by
      exact hx.symm.trans (congrArg (pt k i) (Fin.ext ha))
    by_contra ha
    have h := chooseBlock_lt (k i) (hk i) (s i) a b (Nat.pos_of_ne_zero ha) hab
    have hu' := (pt_lt k i _ _).mpr h
    rw [← chosen_pt, ← chosen_pt, hx, hy] at hu'
    exact hu.not_gt hu'
  rw [length_inversions, ← he, card_firstInversions, position_chosen]

private abbrev IsMinimum {r : ℕ} (k : Fin r → ℕ) (hk : ∀ i, 0 < k i)
    (u : Equiv.Perm (Point k)) :=
  ∀ v ∈ K k hk, len k u ≤ len k (u * v)

private theorem chosen_minimum {r : ℕ} {k : Fin r → ℕ} (hk : ∀ i, 0 < k i)
    (s : ∀ i, Fin (k i)) : IsMinimum k hk (chosen k hk s).val := by
  intro v hv
  let u := chosen k hk s
  let w : P k := ⟨u.val * v, mul_mem u.property (Subgroup.mem_inf.mp hv).1⟩
  have hpos : position k hk u = position k hk w := by
    apply (same_position hk u w).mpr
    change u.val⁻¹ * (u.val * v) ∈ K k hk
    simpa using hv
  calc
    len k u.val = ∑ i, (s i).val := length_chosen hk s
    _ = ∑ i, (position k hk w i).val := by rw [← hpos, position_chosen]
    _ ≤ len k w.val := sum_positions_le_length hk w

private abbrev cutPart {m : ℕ} (r : ℕ) (x : Fin m) : Fin 2 :=
  if x.val < r then 0 else 1

private theorem cutPart_eq_iff {m r : ℕ} {x y : Fin m} :
    cutPart r x = cutPart r y ↔ (x.val < r ↔ y.val < r) := by
  by_cases hx : x.val < r <;> by_cases hy : y.val < r <;> simp [cutPart, hx, hy]

private theorem cut_parabolic {m r : ℕ} (hrm : r ≤ m) :
    fiberSubgroup (cutPart (m := m) r) =
      (permCoxeterSystem m).parabolic
        {i | cutPart r (BraidGroup.strand i) = cutPart r (BraidGroup.strandSucc i)} := by
  -- The configured OwnerReuse import supplies the checked Supplementary.PermParabolic
  -- adapter. Split m into two symbolic sizes, allowing an empty final interval.
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have hindices :
      {i | cutPart (m := r + l) r (BraidGroup.strand i) =
        cutPart r (BraidGroup.strandSucc i)} = blockParabolicSet r l := by
    ext i
    change cutPart r (BraidGroup.strand i) = cutPart r (BraidGroup.strandSucc i) ↔
      i ∈ blockParabolicSet r l
    rw [cutPart_eq_iff, BraidGroup.val_strand, BraidGroup.val_strandSucc, mem_blockParabolicSet]
    omega
  rw [hindices, permCoxeterSystem_parabolic_blockParabolicSet]
  ext w
  simp only [mem_fiberSubgroup, cutPart_eq_iff, Equiv.Perm.mem_range_finSumPermHom_iff]

-- Steps 2 and 4 identify the stabilizer K and factor the surviving right-J
-- minima as u * gamma. Transport uniqueness through that registered
-- factorization. The explicit inversion bound supplies existence, and the
-- local cut equality identifies the standard J needed for uniqueness.
private theorem minimum_unique (N : ℕ) (hr : 2 ≤ N + 1) (k : Fin (N + 1) → ℕ)
    (hk : ∀ i, 0 < k i) (u v : P k) (hu : IsMinimum k hk u.val)
    (hv : IsMinimum k hk v.val) (he : position k hk u = position k hk v) :
    u.val = v.val := by
  let m := ∑ i, k i
  let W := Equiv.Perm (Fin m)
  let cs := permCoxeterSystem m
  let part : Fin m → Fin 2 := cutPart (N + 1)
  let J := fiberSubgroup part
  let I : Set (Fin (m - 1)) :=
    {i | part (BraidGroup.strand i) = part (BraidGroup.strandSucc i)}
  obtain ⟨gamma, _, _, hK, hfac, _⟩ := SurvivingParabolicIntersection N hr k hk
  have hrm : N + 1 ≤ m := calc
    N + 1 = ∑ _ : Fin (N + 1), (1 : ℕ) := by simp
    _ ≤ m := Finset.sum_le_sum (fun i _ => hk i)
  have hJ : J = cs.parabolic I := cut_parabolic hrm
  let conj := (MulAut.conj gamma).toMonoidHom
  change P k ⊓ J.map conj = K k hk at hK
  have happly (w : P k) (hw : IsMinimum k hk w.val) :
      cs.IsMinimalCosetRep I (w.val * gamma) := by
    intro j hj
    have hw' : ∀ z : W, z ∈ P k ⊓ J.map conj → len k w.val ≤ len k (w.val * z) := by
      intro z hz
      apply hw z
      rw [← hK]
      exact hz
    have hmin := ((hfac (w.val * gamma)).mpr ⟨w.val, w.property, hw', rfl⟩).2
    have hj' : j ∈ J := by rwa [hJ]
    exact hmin j hj'
  have hmem : u.val⁻¹ * v.val ∈ P k ⊓ J.map conj :=
    hK.symm ▸ (same_position hk u v).mp he
  obtain ⟨j, hj, hj'⟩ := Subgroup.mem_map.mp (Subgroup.mem_inf.mp hmem).2
  change gamma * j * gamma⁻¹ = u.val⁻¹ * v.val at hj'
  have hquot : (u.val * gamma)⁻¹ * (v.val * gamma) ∈ cs.parabolic I := by
    have h : (u.val * gamma)⁻¹ * (v.val * gamma) = j := by
      calc
        _ = gamma⁻¹ * (u.val⁻¹ * v.val) * gamma := by simp [mul_assoc]
        _ = j := by rw [← hj']; simp [mul_assoc]
    rw [h, ← hJ]
    exact hj
  exact mul_right_cancel
    (CoxeterSystem.IsMinimalCosetRep.eq_of_inv_mul_mem cs (happly u hu) (happly v hv) hquot)

private abbrev IsRepresentative {r : ℕ} (k : Fin r → ℕ) (hk : ∀ i, 0 < k i)
    (u : Equiv.Perm (Point k)) := u ∈ P k ∧ IsMinimum k hk u

private noncomputable def representativeEquiv (N : ℕ) (hr : 2 ≤ N + 1)
    (k : Fin (N + 1) → ℕ) (hk : ∀ i, 0 < k i) :
    (∀ i, Fin (k i)) ≃ {u // IsRepresentative k hk u} where
  toFun s := ⟨(chosen k hk s).val, (chosen k hk s).property, chosen_minimum hk s⟩
  invFun u := position k hk ⟨u.val, u.property.1⟩
  left_inv s := position_chosen hk s
  right_inv u := by
    let v : P k := ⟨u.val, u.property.1⟩
    let s := position k hk v
    apply Subtype.ext
    exact minimum_unique N hr k hk (chosen k hk s) v (chosen_minimum hk s)
      u.property.2 (position_chosen hk s)

-- The ordinary index counts the same choices. Equality of the image tuples
-- is exactly equality in the left-coset quotient of P by the stabilizer.
-- The quotient calculation implements the orbit–stabilizer argument directly
-- in Fin m. The owner's ParabolicCurlsFromBlockRefinements uses finitary
-- permutations of Nat, so this quotient equivalence proves the finite index locally.
private theorem index_eq_positions {r : ℕ} {k : Fin r → ℕ} (hk : ∀ i, 0 < k i) :
    (K k hk).relIndex (P k) = ∏ i, k i := by
  classical
  let H := (K k hk).subgroupOf (P k)
  let toCoset (s : ∀ i, Fin (k i)) : P k ⧸ H := QuotientGroup.mk (chosen k hk s)
  have heq (u v : P k) :
      (QuotientGroup.mk u : P k ⧸ H) = QuotientGroup.mk v ↔
        position k hk u = position k hk v :=
    QuotientGroup.eq.trans (same_position hk u v).symm
  have hinj : Function.Injective toCoset := by
    intro s t h
    have hst := (heq (chosen k hk s) (chosen k hk t)).mp h
    simpa only [position_chosen] using hst
  have hsurj : Function.Surjective toCoset := by
    intro c
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨position k hk v, (heq _ _).mpr ?_⟩
    exact position_chosen hk (position k hk v)
  let e := Equiv.ofBijective toCoset ⟨hinj, hsurj⟩
  change H.index = _
  rw [Subgroup.index_eq_card, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp

end ParabolicCurlIndexLocal

theorem ParabolicCurlPoincareIndex : (
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun t => ((q : R) ^ 2) ^ t)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
      let W := Equiv.Perm (Fin m)
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let firstPoint := fun i : Fin r => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let block := fun x : Fin m => (blockCoordinates x).1
      let P := TauCeti.fiberSubgroup block
      let K := P ⊓ fixingSubgroup W (Set.range firstPoint)
      let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
      let isRepresentative := fun u : W =>
        u ∈ P ∧ ∀ v : W, v ∈ K → length u ≤ length (u * v)
      letI : DecidablePred isRepresentative := Classical.decPred isRepresentative
      let representatives := Finset.filter isRepresentative (Finset.univ : Finset W)
      let weightedIndex := Finset.sum representatives (fun u => (q : R) ^ (2 * length u))
      let β := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      weightedIndex = β ∧
        Subgroup.relIndex K P = Finset.prod Finset.univ k ∧
        ((q : R) = 1 → weightedIndex = (Subgroup.relIndex K P : R))
) :=
(by
  classical
  intro R _ q N r hr k hk m qInteger QP _hQP W blockCoordinates firstPoint block P K length
    isRepresentative representatives weightedIndex β
  let e := ParabolicCurlIndexLocal.representativeEquiv N hr k hk
  let f := fun u : {w : W // isRepresentative w} => (q : R) ^ (2 * length u.val)
  -- Step 4, the final sum in Proposition 5.1. The checked P/K minima
  -- are reindexed by the independent choices of positions within each block.
  -- This polynomial count holds over the coefficient ring before any
  -- Poincaré denominator is inverted.
  have hsum : weightedIndex = ∑ s : (∀ i, Fin (k i)), (q : R) ^ (2 * ∑ i, (s i).val) := by
    calc
      weightedIndex = ∑ u, f u := by
        exact Finset.sum_subtype representatives
          (fun x => by simp only [representatives, Finset.mem_filter, Finset.mem_univ, true_and])
          (fun u => (q : R) ^ (2 * length u))
      _ = _ := by
        symm
        apply Fintype.sum_equiv e
        intro s
        change (q : R) ^ (2 * ∑ i, (s i).val) =
          (q : R) ^ (2 * ParabolicCurlIndexLocal.len k (ParabolicCurlIndexLocal.chosen k hk s).val)
        rw [ParabolicCurlIndexLocal.length_chosen]
  have hweighted : weightedIndex = β := by
    calc
      weightedIndex = ∑ s : (∀ i, Fin (k i)), ∏ i, ((q : R) ^ 2) ^ (s i).val := by
        rw [hsum]
        simp only [pow_mul, Finset.prod_pow_eq_pow_sum]
      _ = ∏ i, ∑ j : Fin (k i), ((q : R) ^ 2) ^ j.val :=
        (Fintype.prod_sum (fun (i : Fin r) (j : Fin (k i)) => ((q : R) ^ 2) ^ j.val)).symm
      _ = β := by
        change _ = ∏ i, ∑ t ∈ Finset.range (k i), ((q : R) ^ 2) ^ t
        simp only [Fin.sum_univ_eq_sum_range]
  have hindex : Subgroup.relIndex K P = ∏ i, k i :=
    ParabolicCurlIndexLocal.index_eq_positions hk
  refine ⟨hweighted, hindex, ?_⟩
  -- The paragraph following (10) specializes the weighted count at q = 1.
  intro hq
  rw [hweighted, hindex, Finset.prod_natCast]
  simp [β, qInteger, hq])
