import Mathlib.GroupTheory.DoubleCoset
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.TypeACoxeterPresentationAndLength

set_option maxHeartbeats 2000000

namespace FusedDoubleCoset
open TauCeti

private abbrev block {r m : ℕ} (k : Fin r → ℕ) (h : (∑ i, k i) = m) (x : Fin m) :=
  (((finSigmaFinEquiv (n := k)).trans (finCongr h)).symm x).1

private abbrev part {m : ℕ} (r : ℕ) (x : Fin m) : Fin 2 :=
  if x.val < r then 0 else 1

private abbrev fiber {m : ℕ} {ι : Type} [DecidableEq ι] (f : Fin m → ι) (i : ι) :=
  Finset.univ.filter (fun x => f x = i)

private abbrev cell {m r : ℕ} (b : Fin m → Fin r) (p : Fin m → Fin 2)
    (w : Equiv.Perm (Fin m)) (i : Fin r) (j : Fin 2) :=
  fiber b i ∩ (fiber p j).map w.toEmbedding

private theorem mem_cell {m r : ℕ} {b : Fin m → Fin r} {p : Fin m → Fin 2}
    {w : Equiv.Perm (Fin m)} {i j x} :
    x ∈ cell b p w i j ↔ b x = i ∧ p (w.symm x) = j := by
  simp only [cell, fiber, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hb, hx⟩
    obtain ⟨y, hy, h⟩ := Finset.mem_map.mp hx
    have he : w y = x := h
    exact ⟨hb, by simpa only [← he, w.symm_apply_apply] using (Finset.mem_filter.mp hy).2⟩
  · rintro ⟨hb, hx⟩
    exact ⟨hb, Finset.mem_map.mpr ⟨w.symm x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, w.apply_symm_apply x⟩⟩

private theorem part_eq_block {m r : ℕ}
    (l : Fin 2 → ℕ) (h0 : l 0 = r) (hl : (∑ j, l j) = m) :
    block l hl = part r := by
  funext x
  let e := (finSigmaFinEquiv (n := l)).trans (finCongr hl)
  obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective x
  change (e.symm (e ⟨j, a⟩)).1 = part r (e ⟨j, a⟩)
  rw [e.symm_apply_apply]
  change j = if (finSigmaFinEquiv (n := l) ⟨j, a⟩).val < r then 0 else 1
  fin_cases j
  · change (0 : Fin 2) = if (finSigmaFinEquiv (n := l) ⟨0, a⟩).val < r then 0 else 1
    have ha := a.isLt
    change a.val < l 0 at ha
    rw [h0] at ha
    have hv : (finSigmaFinEquiv (n := l) ⟨0, a⟩).val = a.val := by
      simp [finSigmaFinEquiv_apply]
    simp [hv, ha]
  · change (1 : Fin 2) = if (finSigmaFinEquiv (n := l) ⟨1, a⟩).val < r then 0 else 1
    have hv : (finSigmaFinEquiv (n := l) ⟨1, a⟩).val = r + a.val := by
      simp [finSigmaFinEquiv_apply, h0]
    have hn : ¬ r + a.val < r := by omega
    simp [hv, hn]

private abbrev Counts {r : ℕ} (k : Fin r → ℕ) :=
  {a : Fin r → ℕ // (∀ i, a i ≤ k i) ∧ (∑ i, a i) = r}

private abbrev Tables {r : ℕ} (k : Fin r → ℕ) (l : Fin 2 → ℕ) :=
  {t : Fin r → Fin 2 → ℕ // (∀ i, (∑ j, t i j) = k i) ∧
    (∀ j, (∑ i, t i j) = l j)}

private abbrev entry {r : ℕ} {k : Fin r → ℕ} (a : Counts k) (j : Fin 2) (i : Fin r) :=
  if j = 0 then a.val i else k i - a.val i

private def countsEquiv {r m : ℕ} (k : Fin r → ℕ) (hk : (∑ i, k i) = m)
    (l : Fin 2 → ℕ) (h0 : l 0 = r) (h1 : l 1 = m - r) : Tables k l ≃ Counts k where
  toFun t := ⟨fun i => t.val i 0, fun i => by
    have h := t.property.1 i
    rw [Fin.sum_univ_two] at h
    change t.val i 0 ≤ k i
    omega, (t.property.2 0).trans h0⟩
  invFun a := ⟨fun i j => entry a j i, fun i => by
    rw [Fin.sum_univ_two]
    simp [entry, Nat.add_sub_of_le (a.property.1 i)], fun j => by
    fin_cases j
    · simpa [entry, h0] using a.property.2
    · change (∑ i, (k i - a.val i)) = l 1
      rw [Finset.sum_tsub_distrib _ (fun i _ => a.property.1 i), hk, a.property.2, h1]⟩
  left_inv t := by
    apply Subtype.ext
    funext i j
    have h := t.property.1 i
    rw [Fin.sum_univ_two] at h
    fin_cases j
    · rfl
    · change k i - t.val i 0 = t.val i 1
      omega
  right_inv a := by
    apply Subtype.ext
    rfl

private theorem orbit_mk_eq {G : Type} [Group G] (H K : Subgroup G) (a b : G) :
    (⟦(a : G ⧸ K)⟧ : MulAction.orbitRel.Quotient H (G ⧸ K)) = ⟦(b : G ⧸ K)⟧ ↔
      DoubleCoset.mk H K a = DoubleCoset.mk H K b := by
  rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff, DoubleCoset.eq]
  constructor
  · rintro ⟨p, hp⟩
    change ((p.val * a : G) : G ⧸ K) = (b : G ⧸ K) at hp
    rw [QuotientGroup.eq] at hp
    exact ⟨p, p.property, (p.val * a)⁻¹ * b, hp, by simp [mul_assoc]⟩
  · rintro ⟨p, hp, j, hj, rfl⟩
    refine ⟨⟨p, hp⟩, ?_⟩
    change ((p * a : G) : G ⧸ K) = ((p * a * j : G) : G ⧸ K)
    simpa only [QuotientGroup.eq, inv_mul_cancel_left] using hj

private noncomputable def orbitEquiv {G : Type} [Group G] (H K : Subgroup G) :
    DoubleCoset.Quotient (H : Set G) (K : Set G) ≃ MulAction.orbitRel.Quotient H (G ⧸ K) :=
  Equiv.ofBijective
    (Quotient.lift (fun a : G => (⟦(a : G ⧸ K)⟧ : MulAction.orbitRel.Quotient H (G ⧸ K)))
      (fun a b h => (orbit_mk_eq H K a b).mpr (DoubleCoset.eq''.mpr h)))
    ⟨fun x y => Quotient.inductionOn₂ x y (fun a b h => (orbit_mk_eq H K a b).mp h),
      fun q => Quotient.inductionOn q fun c => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
        exact ⟨DoubleCoset.mk H K a, rfl⟩⟩

private theorem classification {r m : ℕ} (k : Fin r → ℕ) (hk : (∑ i, k i) = m) (hr : r ≤ m) :
    ∃ e : DoubleCoset.Quotient
        (TauCeti.fiberSubgroup (block k hk) : Set (Equiv.Perm (Fin m)))
        (TauCeti.fiberSubgroup (@part m r) : Set (Equiv.Perm (Fin m))) ≃ Counts k,
      ∀ (w : Equiv.Perm (Fin m)) (j : Fin 2) (i : Fin r),
        entry (e (DoubleCoset.mk (fiberSubgroup (block k hk)) (fiberSubgroup (@part m r)) w)) j i = (cell (block k hk) (part r) w i j).card := by
  -- Manuscript §2, Eq. (8); Xiao §7.2, Proposition 7.3. The checked owner
  -- pair-table clause classifies the orbit quotient of W/J with arbitrary
  -- part sizes, so it covers m = r and zero cells. The full tableau supplier
  -- from the Mackey project requires nonempty parts. Here the orbit relation
  -- gives the same double cosets via DoubleCoset.eq, and the two margins
  -- identify the manuscript's transposed table with its first row.
  let l : Fin 2 → ℕ := fun j => if j = 0 then r else m - r
  have h0 : l 0 = r := rfl
  have h1 : l 1 = m - r := rfl
  have hl : (∑ j, l j) = m := by
    rw [Fin.sum_univ_two, h0, h1]
    omega
  have hp := part_eq_block l h0 hl
  rw [← hp]
  obtain ⟨e, he⟩ :=
    ((ParabolicOrbitTableClassification m).2 r 2 2 k l l hk hl hl).2.2.1
  refine ⟨(orbitEquiv (fiberSubgroup (block k hk)) (fiberSubgroup (block l hl))).trans
      (e.trans (countsEquiv k hk l h0 h1)), fun w j i => ?_⟩
  set t : Tables k l := e ⟦(w : Equiv.Perm (Fin m) ⧸ fiberSubgroup (block l hl))⟧
  have ht := congrFun (congrFun (he w) i) j
  change t.val i j = _ at ht
  -- The coset of w pulls source labels back by w⁻¹.
  simp only [quotientFiberSubgroupEquiv_mk, Function.comp_apply, inv_one, Equiv.Perm.one_apply,
    Equiv.Perm.coe_inv] at ht
  have hcell : (Finset.univ.filter (fun x : Fin m =>
      (block k hk x, block l hl (w.symm x)) = (i, j))) =
      cell (block k hk) (block l hl) w i j := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, mem_cell]
  have hentry : entry (countsEquiv k hk l h0 h1 t) j i = t.val i j :=
    congrArg (fun s : Tables k l => s.val i j) ((countsEquiv k hk l h0 h1).left_inv t)
  change entry (countsEquiv k hk l h0 h1 t) j i = _
  rw [hentry, ht, hcell]


private theorem block_mono {r m : ℕ} (k : Fin r → ℕ) (hk : (∑ i, k i) = m) :
    Monotone (block k hk) := by
  intro a b hab
  let e := (finSigmaFinEquiv (n := k)).trans (finCongr hk)
  change (e.symm a).1 ≤ (e.symm b).1
  by_contra! h
  have h' := finSigmaFinEquiv_lt_finSigmaFinEquiv_iff.mpr
    (Or.inl h : (e.symm b).1 < (e.symm a).1 ∨ _)
  have hba : e (e.symm b) < e (e.symm a) := h'
  simp only [Equiv.apply_symm_apply] at hba
  exact (not_lt_of_ge hab) hba

private theorem part_mono {m : ℕ} (r : ℕ) : Monotone (@part m r) := by
  intro x y hxy
  change x.val ≤ y.val at hxy
  unfold part
  split_ifs with hx hy <;> (first | decide | omega)

private theorem lt_of_adjacent {m : ℕ} {ι : Type} [PartialOrder ι]
    {f : Fin m → ι} (hf : Monotone f) {v : Fin m → Fin m}
    (ha : ∀ t : Fin (m - 1), f (BraidGroup.strand t) = f (BraidGroup.strandSucc t) →
      v (BraidGroup.strand t) < v (BraidGroup.strandSucc t))
    (x y : Fin m) (hxy : x < y) (hfxy : f x = f y) : v x < v y := by
  have hx : x.val < y.val := hxy
  let t : Fin (m - 1) := ⟨x.val, by have := y.isLt; omega⟩
  let z := BraidGroup.strandSucc t
  have hz : z.val = x.val + 1 := rfl
  have hxt : BraidGroup.strand t = x := Fin.ext rfl
  have hxz : x ≤ z := by change x.val ≤ z.val; omega
  have hzy : z ≤ y := by change z.val ≤ y.val; omega
  have hfxz := le_antisymm (hf hxz) ((hf hzy).trans_eq hfxy.symm)
  have hlt : v x < v z := ha t (hxt.symm ▸ hfxz) |>.trans_eq rfl
  rcases eq_or_lt_of_le hzy with he | hzy
  · exact hlt.trans_eq (congrArg v he)
  · exact hlt.trans (lt_of_adjacent hf ha z y hzy (hfxz.symm.trans hfxy))
termination_by y.val - x.val
decreasing_by
  change y.val - (x.val + 1) < y.val - x.val
  omega

private theorem min_sorted {m r : ℕ} {b : Fin m → Fin r} {p : Fin m → Fin 2}
    (hb : Monotone b) (hp : Monotone p) (d : Equiv.Perm (Fin m))
    (hmin : ∀ w : Equiv.Perm (Fin m),
      DoubleCoset.mk (fiberSubgroup b) (fiberSubgroup p) w =
        DoubleCoset.mk (fiberSubgroup b) (fiberSubgroup p) d →
      (permCoxeterSystem m).length d ≤ (permCoxeterSystem m).length w) :
    (∀ j, StrictMonoOn d (fiber p j : Set (Fin m))) ∧
      ∀ i, StrictMonoOn d.symm (fiber b i : Set (Fin m)) := by
  -- Manuscript §4 and Xiao §7.2, steps 1–2: recover the ordered matching
  -- from a finite length minimizer. The manuscript counts inversions to
  -- prove minimality. Here the checked adjacent-descent criteria let a
  -- right or left swap contradict minimality inside the corresponding part.
  -- Monotonicity of the colorings makes each fiber an interval.
  have hright (t : Fin (m - 1))
      (h : p (BraidGroup.strand t) = p (BraidGroup.strandSucc t)) :
      d (BraidGroup.strand t) < d (BraidGroup.strandSucc t) := by
    have hs : (permCoxeterSystem m).simple t ∈ fiberSubgroup p := by
      rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]
      exact swap_mem_fiberSubgroup h
    by_contra! hbad
    have hne := d.injective.ne (BraidGroup.strand_ne_strandSucc t)
    have hdesc := isRightDescent_permCoxeterSystem_iff.mpr (lt_of_le_of_ne hbad hne.symm)
    exact (not_lt_of_ge (hmin _ (DoubleCoset.mk_mul_mem ⟨_, hs⟩ d))) hdesc
  have hleft (t : Fin (m - 1))
      (h : b (BraidGroup.strand t) = b (BraidGroup.strandSucc t)) :
      d.symm (BraidGroup.strand t) < d.symm (BraidGroup.strandSucc t) := by
    have hs : (permCoxeterSystem m).simple t ∈ fiberSubgroup b := by
      rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]
      exact swap_mem_fiberSubgroup h
    by_contra! hbad
    have hne := d.symm.injective.ne (BraidGroup.strand_ne_strandSucc t)
    have hdesc := isLeftDescent_permCoxeterSystem_iff.mpr (lt_of_le_of_ne hbad hne.symm)
    exact (not_lt_of_ge (hmin _ (DoubleCoset.mk_mem_mul ⟨_, hs⟩ d))) hdesc
  constructor
  · intro j x hx y hy hxy
    exact lt_of_adjacent hp hright x y hxy
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  · intro i x hx y hy hxy
    exact lt_of_adjacent hb hleft x y hxy
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

private abbrev offset {r m : ℕ} (k : Fin r → ℕ) (hk : (∑ i, k i) = m) (x : Fin m) :=
  (((finSigmaFinEquiv (n := k)).trans (finCongr hk)).symm x).2.val

private abbrev selected {r m : ℕ} (k : Fin r → ℕ) (hk : (∑ i, k i) = m)
    (a : Counts k) (i : Fin r) :=
  (fiber (block k hk) i).filter (fun x => offset k hk x < a.val i)

private theorem card_selected {r m : ℕ} (k : Fin r → ℕ) (hk : (∑ i, k i) = m)
    (a : Counts k) (i : Fin r) : (selected k hk a i).card = a.val i := by
  let e := (finSigmaFinEquiv (n := k)).trans (finCongr hk)
  let f : Fin (a.val i) ↪ Fin m :=
    ⟨fun j => e ⟨i, Fin.castLE (a.property.1 i) j⟩,
      fun x y h => Fin.ext (congrArg (fun z => z.2.val) (e.injective h))⟩
  have hs : selected k hk a i = Finset.univ.map f := by
    ext x
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective x
    have hb : block k hk (e ⟨b, j⟩) = b := by
      change (e.symm (e ⟨b, j⟩)).1 = b
      rw [e.symm_apply_apply]
    have hj : offset k hk (e ⟨b, j⟩) = j.val := by
      change (e.symm (e ⟨b, j⟩)).2.val = j.val
      rw [e.symm_apply_apply]
    simp only [selected, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
      hb, hj, Finset.mem_map]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨⟨j.val, h⟩, rfl⟩
    · rintro ⟨u, hu⟩
      have h := e.injective (show e ⟨i, Fin.castLE (a.property.1 i) u⟩ = e ⟨b, j⟩ from hu)
      exact ⟨(congrArg Sigma.fst h).symm, (congrArg (fun z => z.2.val) h) ▸ u.isLt⟩
  rw [hs, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem offset_mono {r m : ℕ} (k : Fin r → ℕ) (hk : (∑ i, k i) = m)
    {x y : Fin m} (hxy : x < y) (hb : block k hk x = block k hk y) :
    offset k hk x < offset k hk y := by
  let e := (finSigmaFinEquiv (n := k)).trans (finCongr hk)
  have h : finSigmaFinEquiv (e.symm x) < finSigmaFinEquiv (e.symm y) := by
    change e (e.symm x) < e (e.symm y)
    simpa only [Equiv.apply_symm_apply] using hxy
  exact ((finSigmaFinEquiv_lt_finSigmaFinEquiv_iff.mp h).resolve_left
    (not_lt_of_ge hb.ge)).2

private theorem cell_complement {m r : ℕ} (b : Fin m → Fin r) (cut : ℕ)
    (d : Equiv.Perm (Fin m)) (i : Fin r) :
    cell b (part cut) d i 1 = fiber b i \ cell b (part cut) d i 0 := by
  ext x
  simp only [mem_cell, Finset.mem_sdiff, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold part
  split_ifs <;> simp


private theorem selected_of_sorted {r m : ℕ} (k : Fin r → ℕ) (hk : (∑ i, k i) = m)
    (a : Counts k) (d : Equiv.Perm (Fin m)) (i : Fin r)
    (hmono : StrictMonoOn d.symm (fiber (block k hk) i : Set (Fin m)))
    (hc : (cell (block k hk) (part r) d i 0).card = a.val i) :
    cell (block k hk) (part r) d i 0 = selected k hk a i := by
  -- Xiao §7.2, step 1. The increasing inverse puts the first source
  -- part at the start of every target block. Its cell cardinal fixes the cut.
  let S := cell (block k hk) (part r) d i 0
  let T := selected k hk a i
  have hcard : S.card = T.card := hc.trans (card_selected k hk a i).symm
  have lower {x y : Fin m} (hx : x ∈ fiber (block k hk) i) (hxy : x < y) (hy : y ∈ S) :
      x ∈ S := by
    obtain ⟨hyb, hpart⟩ := mem_cell.mp hy
    have hy' : y ∈ fiber (block k hk) i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb⟩
    have h := hmono hx hy' hxy
    change (d.symm x).val < (d.symm y).val at h
    have hcut : (d.symm y).val < r := by
      by_contra! hn
      simp [part, hn] at hpart
    exact mem_cell.mpr ⟨(Finset.mem_filter.mp hx).2, by simp [part, h.trans hcut]⟩
  by_cases hST : S ⊆ T
  · exact Finset.eq_of_subset_of_card_le hST hcard.ge
  · apply (Finset.eq_of_subset_of_card_le ?_ hcard.le).symm
    obtain ⟨y, hyS, hyT⟩ := Finset.not_subset.mp hST
    have hyb : block k hk y = i := (mem_cell.mp hyS).1
    have hyB : y ∈ fiber (block k hk) i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb⟩
    intro x hxT
    obtain ⟨hxB, hxlt⟩ := Finset.mem_filter.mp hxT
    have hxy : x < y := by
      by_contra! hle
      apply hyT
      refine Finset.mem_filter.mpr ⟨hyB, ?_⟩
      rcases eq_or_lt_of_le hle with he | hlt
      · exact he.symm ▸ hxlt
      · exact (offset_mono k hk hlt (hyb.trans (Finset.mem_filter.mp hxB).2.symm)).trans hxlt
    exact lower hxB hxy hyS

private theorem eq_of_sorted_images {m : ℕ} (w d : Equiv.Perm (Fin m))
    (A : Finset (Fin m)) (hw : StrictMonoOn w (A : Set (Fin m)))
    (hd : StrictMonoOn d (A : Set (Fin m)))
    (hmap : A.map w.toEmbedding = A.map d.toEmbedding) {x : Fin m} (hx : x ∈ A) :
    w x = d x := by
  -- Xiao §7.2, step 2. The increasing matching of the same source and
  -- target part is unique, including when the two parts are empty.
  let e := A.orderIsoOfFin rfl
  have ordered (v : Equiv.Perm (Fin m)) (hv : StrictMonoOn v (A : Set (Fin m)))
      (h : A.map v.toEmbedding = A.map d.toEmbedding) :
      (fun i => v (e i)) = (A.map d.toEmbedding).orderEmbOfFin (Finset.card_map _) := by
    apply Finset.orderEmbOfFin_unique
    · intro i
      rw [← h]
      exact Finset.mem_map.mpr ⟨(e i).val, (e i).property, rfl⟩
    · intro i j hij
      exact hv (e i).property (e j).property (e.strictMono hij)
  have hall := (ordered w hw hmap).trans (ordered d hd rfl).symm
  simpa only [e.apply_symm_apply] using congrFun hall (e.symm ⟨x, hx⟩)

private theorem common_image {m r : ℕ} (b : Fin m → Fin r) (p : Fin m → Fin 2)
    (w d : Equiv.Perm (Fin m)) (j : Fin 2)
    (h : ∀ i, cell b p w i j = cell b p d i j) :
    (fiber p j).map w.toEmbedding = (fiber p j).map d.toEmbedding := by
  ext x
  have he := Finset.ext_iff.mp (h (b x)) x
  simpa only [cell, Finset.mem_inter, fiber, Finset.mem_filter, Finset.mem_univ,
    true_and] using he

private theorem intersection {m r : ℕ} (b : Fin m → Fin r) (p : Fin m → Fin 2)
    (d : Equiv.Perm (Fin m)) (a0 a1 : Fin r → ℕ)
    (h0 : ∀ i, (cell b p d i 0).card = a0 i)
    (h1 : ∀ i, (cell b p d i 1).card = a1 i) :
    let K := fiberSubgroup b ⊓ (fiberSubgroup p).map (MulAut.conj d).toMonoidHom
    K = fiberSubgroup (fun x => (b x, p (d.symm x))) ∧
      Nonempty (K ≃* ∀ i, Equiv.Perm (Fin (a0 i)) × Equiv.Perm (Fin (a1 i))) := by
  -- Xiao §7.4. The two preservation conditions intersect as pair-color
  -- preservation. The subgroup is the product of the cell permutation groups.
  dsimp only
  have hc : (fiberSubgroup p).map (MulAut.conj d).toMonoidHom =
      fiberSubgroup (fun x => p (d.symm x)) :=
    fiberSubgroup_map_conj d (fun x y => by simp only [Equiv.symm_apply_apply])
  rw [hc, fiberSubgroup_inf]
  refine ⟨rfl, ⟨(fiberSubgroupMulEquivPiPerm (fun x => (b x, p (d.symm x)))).trans ?_⟩⟩
  let F (i : Fin r) (j : Fin 2) := Equiv.Perm {x : Fin m // (b x, p (d.symm x)) = (i, j)}
  let curry : (∀ c : Fin r × Fin 2, F c.1 c.2) ≃* ∀ i j, F i j :=
    { toFun := fun f i j => f (i, j)
      invFun := fun f c => f c.1 c.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let onCell (i : Fin r) (j : Fin 2) (n : ℕ) (h : (cell b p d i j).card = n) :
      F i j ≃* Equiv.Perm (Fin n) :=
    ((Equiv.subtypeEquiv (Equiv.refl (Fin m))
      (fun x => by
        simpa only [Equiv.refl_apply, Prod.mk.injEq] using
          (mem_cell (b := b) (p := p) (w := d) (i := i) (j := j) (x := x)).symm)).trans
        ((cell b p d i j).equivFin.trans (finCongr h))).permCongrHom
  let merge (i : Fin r) : (∀ j, F i j) ≃* F i 0 × F i 1 :=
    { toEquiv := piFinTwoEquiv (F i)
      map_mul' := fun _ _ => rfl }
  exact curry.trans (MulEquiv.piCongrRight fun i =>
    (merge i).trans (MulEquiv.prodCongr (onCell i 0 _ (h0 i)) (onCell i 1 _ (h1 i))))

end FusedDoubleCoset

theorem ParabolicDoubleCosetMatrices : (
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    let entry := fun (α : Counts) (j : Fin 2) (i : Fin r) =>
      if j = 0 then α.val i else k i - α.val i
    let selected := fun (α : Counts) (i : Fin r) =>
      Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
    ∃ classify : Equiv (DoubleCoset.Quotient (P : Set W) (J : Set W)) Counts,
      (∀ (w : W) (j : Fin 2) (i : Fin r),
        entry (classify (DoubleCoset.mk P J w)) j i =
          Finset.card (B i ∩ Finset.map (Equiv.toEmbedding w) (A j))) ∧
      ∀ α : Counts, ∃ d : W,
        DoubleCoset.mk P J d = Equiv.symm classify α ∧
        (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) ∧
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected α i ∧
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected α i) ∧
        (∀ w : W, DoubleCoset.mk P J w = DoubleCoset.mk P J d →
          length d ≤ length w ∧ (length w = length d → w = d)) ∧
        let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J
        K = TauCeti.fiberSubgroup (fun x : Fin m => (block x, part (Equiv.symm d x))) ∧
        Nonempty (MulEquiv (↥K)
          (∀ i : Fin r, Equiv.Perm (Fin (α.val i)) × Equiv.Perm (Fin (k i - α.val i))))
) :=
(by
  classical
  intro N r hr k hk m W coords block part B A P J length Counts entry selected
  have hrm : r ≤ m := by
    calc
      r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i : Fin r, k i := Finset.sum_le_sum (fun i _ => hk i)
      _ = m := rfl
  obtain ⟨classify, hclassify⟩ := FusedDoubleCoset.classification k (m := m) rfl hrm
  refine ⟨classify, hclassify, ?_⟩
  intro a
  let q := classify.symm a
  let members : Finset W := Finset.univ.filter (fun w => DoubleCoset.mk P J w = q)
  have hnonempty : members.Nonempty := by
    obtain ⟨w, hw⟩ := Quotient.exists_rep q
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  obtain ⟨d, hd, hleast⟩ := Finset.exists_min_image members length hnonempty
  have hdq : DoubleCoset.mk P J d = q := (Finset.mem_filter.mp hd).2
  have hmin (w : W) (hw : DoubleCoset.mk P J w = DoubleCoset.mk P J d) :
      length d ≤ length w :=
    hleast w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.trans hdq⟩)
  have hb : Monotone block := FusedDoubleCoset.block_mono k (m := m) rfl
  have hp : Monotone part := FusedDoubleCoset.part_mono r
  have cells (w : W) (hw : DoubleCoset.mk P J w = q)
      (hback : ∀ i, StrictMonoOn w.symm (B i : Set (Fin m))) :
      ∀ i, FusedDoubleCoset.cell block part w i 0 = selected a i ∧
        FusedDoubleCoset.cell block part w i 1 = B i \ selected a i := by
    have hwa : classify (DoubleCoset.mk P J w) = a :=
      (congrArg classify hw).trans (classify.apply_symm_apply a)
    intro i
    have hc := hclassify w 0 i
    change FusedDoubleCoset.entry (classify (DoubleCoset.mk P J w)) 0 i =
      (FusedDoubleCoset.cell block part w i 0).card at hc
    rw [hwa] at hc
    have hs : FusedDoubleCoset.cell block part w i 0 = selected a i :=
      FusedDoubleCoset.selected_of_sorted k (m := m) rfl a w i (hback i) hc.symm
    exact ⟨hs, (FusedDoubleCoset.cell_complement block r w i).trans
      (congrArg (fun s => B i \ s) hs)⟩
  obtain ⟨hdmono, hdback⟩ := FusedDoubleCoset.min_sorted hb hp d hmin
  have hdcells := cells d hdq hdback
  refine ⟨d, hdq, hdmono, hdcells, ?_, ?_⟩
  · intro w hw
    refine ⟨hmin w hw, fun hlen => ?_⟩
    have hwmin (v : W) (hv : DoubleCoset.mk P J v = DoubleCoset.mk P J w) : length w ≤ length v :=
      hlen.trans_le (hmin v (hv.trans hw))
    obtain ⟨hwmono, hwback⟩ := FusedDoubleCoset.min_sorted hb hp w hwmin
    have hwcells := cells w (hw.trans hdq) hwback
    have same (j : Fin 2) (i : Fin r) :
        FusedDoubleCoset.cell block part w i j = FusedDoubleCoset.cell block part d i j := by
      fin_cases j
      · exact (hwcells i).1.trans (hdcells i).1.symm
      · exact (hwcells i).2.trans (hdcells i).2.symm
    apply Equiv.ext
    intro x
    let j := part x
    have hmap := FusedDoubleCoset.common_image block part w d j (same j)
    have hx : x ∈ A j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact FusedDoubleCoset.eq_of_sorted_images w d (A j) (hwmono j) (hdmono j) hmap hx
  · have hda : classify (DoubleCoset.mk P J d) = a :=
      (congrArg classify hdq).trans (classify.apply_symm_apply a)
    have hcard (j : Fin 2) (i : Fin r) :
        (FusedDoubleCoset.cell block part d i j).card = entry a j i := by
      have h := (hclassify d j i).symm
      change (FusedDoubleCoset.cell block part d i j).card =
        FusedDoubleCoset.entry (classify (DoubleCoset.mk P J d)) j i at h
      rw [hda] at h
      exact h
    exact FusedDoubleCoset.intersection block part d a.val (fun i => k i - a.val i)
      (hcard 0) (hcard 1))
