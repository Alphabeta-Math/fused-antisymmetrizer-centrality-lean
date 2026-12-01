import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification

set_option maxHeartbeats 2000000

namespace SortedStrip

def sumRows (f : Nat → Nat) (a : Nat) : Nat :=
  (Finset.range a).sum f

private theorem prefix_succ (f : Nat → Nat) (a : Nat) :
    sumRows f (a + 1) = sumRows f a + f a :=
  Finset.sum_range_succ f a

private theorem prefix_last (f : Nat → Nat) {n : Nat} (hn : 0 < n) :
    sumRows f n = sumRows f (n - 1) + f (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  exact prefix_succ f (n - 1)

private theorem prefix_mono (f : Nat → Nat) : Monotone (sumRows f) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => rw [prefix_succ]; exact ih.trans (Nat.le_add_right _ _)

private theorem prefix_stable {f : Nat → Nat} {a b : Nat}
    (hab : a ≤ b) (hzero : ∀ x ≥ a, f x = 0) : sumRows f b = sumRows f a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih => rw [prefix_succ, hzero b hab, Nat.add_zero, ih]

private theorem lastIndex {P : Nat → Prop} [DecidablePred P] {a : Nat}
    (h : ∃ x < a, P x) : ∃ i < a, P i ∧ ∀ x < a, P x → x ≤ i := by
  let s := (Finset.range a).filter P
  have hs : s.Nonempty := by
    obtain ⟨x, hx, hp⟩ := h
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hp⟩⟩
  have hi := Finset.mem_filter.mp (s.max'_mem hs)
  exact ⟨s.max' hs, Finset.mem_range.mp hi.1, hi.2, fun x hx hp =>
    s.le_max' x (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hp⟩)⟩

private theorem row_pos_iff (shape : YoungDiagram) (a : Nat) :
    0 < shape.rowLen a ↔ a < shape.colLen 0 :=
  YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen

private theorem row_zero (shape : YoungDiagram) {a : Nat} (h : shape.colLen 0 ≤ a) :
    shape.rowLen a = 0 :=
  Nat.eq_zero_of_not_pos (fun hp => (Nat.not_lt_of_ge h) ((row_pos_iff shape a).mp hp))

private theorem prefix_card (shape : YoungDiagram) :
    sumRows shape.rowLen (shape.colLen 0) = shape.card := by
  rw [← YoungDiagram.sum_rowLens_eq_card]
  simp only [sumRows, YoungDiagram.rowLens, Finset.sum_eq_multiset_sum, Finset.range_val,
    Multiset.range, Multiset.map_coe, Multiset.sum_coe]

private theorem rows_bounded (shape : YoungDiagram) {n : Nat}
    (h : shape.card ≤ sumRows shape.rowLen n) : shape.colLen 0 ≤ n := by
  by_contra! hn
  have hp := (row_pos_iff shape n).mpr hn
  have hle := prefix_mono shape.rowLen (show n + 1 ≤ shape.colLen 0 by omega)
  rw [prefix_card, prefix_succ] at hle
  omega

-- Mathlib reads the entries of a sorted row list directly at bounded indices.
-- Past the list, the constructor has no cells, which gives the padded value zero.
private theorem diagramOfRows {n : Nat} (f : Nat → Nat) (hf : Antitone f)
    (hzero : ∀ x ≥ n, f x = 0) : ∃ shape : YoungDiagram, shape.rowLen = f := by
  let w := (List.range n).map f
  have hw : w.SortedGE := (List.pairwise_le_range.map f (fun x y (h : x ≤ y) => show f y ≤ f x from hf h)).sortedGE
  have hwn : w.length = n := by simp [w]
  refine ⟨YoungDiagram.ofRowLens w hw, funext fun x => ?_⟩
  by_cases hx : x < n
  · have hxi : x < w.length := by simpa only [hwn]
    simpa [w] using (YoungDiagram.rowLen_ofRowLens (hw := hw) ⟨x, hxi⟩)
  · rw [hzero x (by omega)]
    apply Nat.eq_zero_of_not_pos
    intro hp
    have hm : (x, 0) ∈ YoungDiagram.ofRowLens w hw :=
      YoungDiagram.mem_iff_lt_rowLen.mpr hp
    obtain ⟨hxi, _⟩ := YoungDiagram.mem_ofRowLens.mp hm
    exact hx (by simpa only [hwn] using hxi)

-- Interlacing implies antitonicity. Cell inclusion then computes the strip size
-- by subtracting the constructed cardinal from the original one.
private theorem diagramOfStrip (lam : YoungDiagram) {n c : Nat} (f : Nat → Nat)
    (hzero : ∀ x ≥ n, lam.rowLen x = 0)
    (hstrip : ∀ x, lam.rowLen (x + 1) ≤ f x ∧ f x ≤ lam.rowLen x)
    (htotal : sumRows f n + c = lam.card) :
    ∃ mu : YoungDiagram, mu.rowLen = f ∧ mu.card = sumRows f n ∧
      (lam.cells \ mu.cells).card = c := by
  have hstep : ∀ x, f (x + 1) ≤ f x :=
    fun x => (hstrip (x + 1)).2.trans (hstrip x).1
  have hf : Antitone f := antitone_nat_of_succ_le hstep
  have hfzero (x : Nat) (hx : n ≤ x) : f x = 0 :=
    Nat.eq_zero_of_le_zero ((hstrip x).2.trans_eq (hzero x hx))
  obtain ⟨mu, hmu⟩ := diagramOfRows f hf hfzero
  have hheight : mu.colLen 0 ≤ n := by
    by_contra! hh
    have hp := (row_pos_iff mu n).mpr hh
    rw [hmu, hfzero n le_rfl] at hp
    exact (Nat.lt_irrefl _) hp
  have hcard : mu.card = sumRows f n := by
    rw [prefix_stable hheight (fun x hx => by rw [← hmu, row_zero mu hx]),
      ← hmu, prefix_card]
  have hsub : mu.cells ⊆ lam.cells := by
    intro p hp
    have hp' := YoungDiagram.mem_iff_lt_rowLen.mp hp
    rw [hmu] at hp'
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (hp'.trans_le (hstrip p.1).2)
  refine ⟨mu, hmu, hcard, ?_⟩
  rw [Finset.card_sdiff_of_subset hsub]
  change lam.card - mu.card = c
  omega

private def greedyRow (L : Nat → Nat) (c i x : Nat) : Nat :=
  if x < i then L x else if x = i then L i - c + L (i + 1) else L (x + 1)

private theorem greedy_interlace {L : Nat → Nat} {c i : Nat}
    (hL : Antitone L) (hi : c ≤ L i) (hinext : L (i + 1) ≤ c) (x : Nat) :
    L (x + 1) ≤ greedyRow L c i x ∧ greedyRow L c i x ≤ L x := by
  by_cases hxi : x < i
  · simpa [greedyRow, hxi] using hL (Nat.le_succ x)
  · by_cases hx : x = i
    · subst x
      simp only [greedyRow, lt_irrefl, ite_false, ite_true]
      omega
    · simpa [greedyRow, hxi, hx] using hL (Nat.le_succ x)

private theorem greedy_prefix {L : Nat → Nat} {c i : Nat} (hi : c ≤ L i)
    (a : Nat) :
    (a ≤ i → sumRows (greedyRow L c i) a = sumRows L a) ∧
    (i < a → sumRows (greedyRow L c i) a + c = sumRows L (a + 1)) := by
  induction a with
  | zero => simp [sumRows]
  | succ a ih =>
    constructor
    · intro h
      have hai : a < i := by omega
      rw [prefix_succ, prefix_succ, ih.1 (by omega)]
      simp [greedyRow, hai]
    · intro h
      by_cases hai : a = i
      · subst a
        rw [prefix_succ, ih.1 le_rfl]
        simp only [greedyRow, lt_irrefl, ite_false, ite_true]
        rw [prefix_succ L (i + 1), prefix_succ L i]
        omega
      · have hia : i < a := by omega
        rw [prefix_succ, prefix_succ L (a + 1)]
        have he := ih.2 hia
        simp only [greedyRow, Nat.not_lt_of_ge hia.le, hai, ite_false]
        omega

private theorem greedyData (lam : YoungDiagram) (n : Nat) (k : Fin n → Nat)
    (hn : 0 < n) (hk : Antitone k) (hpos : ∀ j, 0 < k j)
    (hcard : lam.card = sumRows (fun x => if h : x < n then k ⟨x, h⟩ else 0) n)
    (hdom : ∀ a, sumRows (fun x => if h : x < n then k ⟨x, h⟩ else 0) a ≤
      sumRows lam.rowLen a) :
    let b := fun x => if h : x < n then k ⟨x, h⟩ else 0
    let c := b (n - 1)
    ∃ i < n, c ≤ lam.rowLen i ∧ (∀ x < n, c ≤ lam.rowLen x → x ≤ i) ∧
      (∀ x ≥ n, lam.rowLen x = 0) ∧
      (∀ x, lam.rowLen (x + 1) ≤ greedyRow lam.rowLen c i x ∧
        greedyRow lam.rowLen c i x ≤ lam.rowLen x) ∧
      sumRows (greedyRow lam.rowLen c i) n = sumRows b (n - 1) ∧
      (∀ a, sumRows b (min a (n - 1)) ≤ sumRows (greedyRow lam.rowLen c i) a) := by
  classical
  intro b c
  have hb (x : Nat) (hx : x < n) : b x = k ⟨x, hx⟩ := dite_eq_left hx
  have hc : 0 < c := by
    change 0 < b (n - 1)
    rw [hb _ (by omega)]
    exact hpos _
  have hsmall (x : Nat) (hx : x < n) : c ≤ b x := by
    change b (n - 1) ≤ b x
    rw [hb _ (by omega), hb _ hx]
    exact hk (show x ≤ n - 1 by omega)
  have hheight := rows_bounded lam (hcard.le.trans (hdom n))
  have hzero (x : Nat) (hx : n ≤ x) : lam.rowLen x = 0 := row_zero lam (hheight.trans hx)
  have htotal : sumRows lam.rowLen n = sumRows b n := by
    rw [prefix_stable hheight (fun x hx => row_zero lam hx), prefix_card, hcard]
  -- Lemma 7.6, first paragraph (cf. CP Lemma 6.2): use the last eligible row.
  have h0 : b 0 ≤ lam.rowLen 0 := by
    have h := hdom 1
    change sumRows b 1 ≤ sumRows lam.rowLen 1 at h
    simpa [sumRows] using h
  obtain ⟨i, hin, hi, himax⟩ :=
    lastIndex (P := fun x => c ≤ lam.rowLen x) ⟨0, hn, (hsmall 0 hn).trans h0⟩
  have hinext : lam.rowLen (i + 1) < c := by
    by_cases h : i + 1 < n
    · exact Nat.lt_of_not_ge (fun hle => by have := himax (i + 1) h hle; omega)
    · rwa [hzero _ (by omega)]
  have hstrip := greedy_interlace (fun _ _ h => lam.rowLen_anti _ _ h) hi hinext.le
  have hsplit : sumRows b n = sumRows b (n - 1) + c := prefix_last b hn
  have hgn : sumRows (greedyRow lam.rowLen c i) n = sumRows b (n - 1) := by
    have h := (greedy_prefix hi n).2 hin
    rw [prefix_succ, hzero n le_rfl, Nat.add_zero, htotal, hsplit] at h
    omega
  refine ⟨i, hin, hi, himax, hzero, hstrip, hgn, fun a => ?_⟩
  by_cases han : a < n
  · rw [Nat.min_eq_left (show a ≤ n - 1 by omega)]
    by_cases hai : a ≤ i
    · rw [(greedy_prefix hi a).1 hai]
      exact hdom a
    · have h := (greedy_prefix hi a).2 (by omega)
      have hd := hdom (a + 1)
      change sumRows b (a + 1) ≤ sumRows lam.rowLen (a + 1) at hd
      rw [prefix_succ] at hd
      have := hsmall a han
      omega
  · rw [Nat.min_eq_right (show n - 1 ≤ a by omega), ← hgn]
    exact prefix_mono _ (by omega)

/-- The visible predecessor from the greedy part of Lemma 7.6, for use in the
branching argument even when there is no lower bound on the output height. -/
theorem greedy (n : Nat) (k : Fin n → Nat) (hn : 0 < n) (hk : Antitone k)
    (hpos : ∀ j, 0 < k j) (lam : YoungDiagram) :
    let b := fun x => if h : x < n then k ⟨x, h⟩ else 0
    lam.card = sumRows b n →
    (∀ a, sumRows b a ≤ sumRows lam.rowLen a) →
    ∃ mu : YoungDiagram, mu.card = sumRows b (n - 1) ∧
      (∀ a, sumRows b (min a (n - 1)) ≤ sumRows mu.rowLen a) ∧
      (∀ x, lam.rowLen (x + 1) ≤ mu.rowLen x ∧ mu.rowLen x ≤ lam.rowLen x) ∧
      (lam.cells \ mu.cells).card = b (n - 1) := by
  intro b hcard hdom
  obtain ⟨i, _, _, _, hzero, hstrip, hgn, hgdom⟩ :=
    greedyData lam n k hn hk hpos hcard hdom
  have htotal : sumRows (greedyRow lam.rowLen (b (n - 1)) i) n + b (n - 1) = lam.card := by
    rw [hgn, hcard]
    exact (prefix_last b hn).symm
  obtain ⟨mu, hmu, hmucard, hskew⟩ := diagramOfStrip lam _ hzero hstrip htotal
  rw [← hmu] at hstrip hgn hgdom hmucard
  exact ⟨mu, hmucard.trans hgn, hgdom, hstrip, hskew⟩


private def movedRow (g : Nat → Nat) (u t x : Nat) : Nat :=
  (if x = u then g x - 1 else g x) + (if x = t then 1 else 0)

private theorem moved_prefix (g : Nat → Nat) {u t : Nat} (hu : 0 < g u) (a : Nat) :
    sumRows (movedRow g u t) a + (if u < a then 1 else 0) =
      sumRows g a + (if t < a then 1 else 0) := by
  have hrow (x : Nat) :
      movedRow g u t x + (if x = u then 1 else 0) = g x + (if x = t then 1 else 0) := by
    by_cases h : x = u
    · subst x
      simp only [movedRow, ite_true]
      omega
    · simp [movedRow, h]
  have hs := Finset.sum_congr (s₁ := Finset.range a) rfl (fun x _ => hrow x)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, sumRows] using hs

private theorem repairRows {L b : Nat → Nat} {c i t n : Nat}
    (hL : Antitone L) (htn : t + 1 < n) (htpos : 0 < L t)
    (hi : c ≤ L i) (himax : ∀ x < n, c ≤ L x → x ≤ i)
    (hsmall : ∀ x < n, c ≤ b x) (hdom : ∀ a, sumRows b a ≤ sumRows L a)
    (hstrict : sumRows b (t + 1) < sumRows L (t + 1)) :
    let g := greedyRow L c i
    (∀ x, L (x + 1) ≤ g x ∧ g x ≤ L x) →
    (∀ a, sumRows b (min a (n - 1)) ≤ sumRows g a) →
    g t = 0 →
    ∃ f : Nat → Nat, 0 < f t ∧ sumRows f n = sumRows g n ∧
      (∀ x, L (x + 1) ≤ f x ∧ f x ≤ L x) ∧
      (∀ a, sumRows b (min a (n - 1)) ≤ sumRows f a) := by
  intro g hstrip hgdom hgt
  -- Lemma 7.6: a zero greedy row at t forces the next original row to vanish.
  -- Prefix a counts a rows, whereas row t is the manuscript's row r = t + 1.
  have hnext : L (t + 1) = 0 := Nat.eq_zero_of_le_zero ((hstrip t).1.trans_eq hgt)
  have htc : L t ≤ c := by
    by_contra! h
    have hti := himax t (by omega) h.le
    change greedyRow L c i t = 0 at hgt
    by_cases hlt : t < i
    · simp [greedyRow, hlt] at hgt
      omega
    · have heq : t = i := by omega
      rw [← heq] at hgt
      simp only [greedyRow, lt_irrefl, ite_false, ite_true] at hgt
      omega
  -- A last tight prefix and a last equal row are selected in finite ranges.
  -- Dominance makes natural subtraction exact, so zero slack means equality.
  let slack (a : Nat) := sumRows L a - sumRows b a
  obtain ⟨j, hjt, hjzero, hjmax⟩ :=
    lastIndex (P := fun a => slack a = 0) (a := t + 1) ⟨0, Nat.zero_lt_succ t, rfl⟩
  have hj : sumRows L j = sumRows b j := by
    have hd := hdom j
    dsimp only [slack] at hjzero
    omega
  have hslack (a : Nat) (hja : j < a) (hat : a ≤ t + 1) : sumRows b a < sumRows L a := by
    by_cases ha : a = t + 1
    · simpa only [ha] using hstrict
    · by_contra! h
      have hazero : slack a = 0 := by dsimp only [slack]; omega
      have := hjmax a (by omega) hazero
      omega
  have hjlarge : c < L j := by
    have h := hslack (j + 1) (by omega) (by omega)
    rw [prefix_succ b, prefix_succ L, hj] at h
    have := hsmall j (by omega)
    omega
  obtain ⟨u, hut, huj, humax⟩ :=
    lastIndex (P := fun x => L x = L j) ⟨j, hjt, rfl⟩
  have hju := humax j hjt rfl
  have hul : c < L u := huj.symm ▸ hjlarge
  have hut' : u < t := by
    by_contra! h
    have heq : u = t := by omega
    rw [heq] at hul
    omega
  have hui := himax u (by omega) hul.le
  have hudrop : L (u + 1) < L u := by
    apply lt_of_le_of_ne (hL (Nat.le_succ u))
    intro heq
    have := humax (u + 1) (by omega) (heq.trans huj)
    omega
  /- CP arXiv:2001.11372v1, Theorem 8.3(3), p. 38, claims agreement through
     the last plateau row. For N = 2, k = (3,2,2,2), λ = (4,4,1),
     that row is row 2 and the greedy predecessor is (4,3).
     As in Lemma 7.6 and literature-errors.md entry 4, use the strict gap
     above the lower interlacing bound. -/
  have hgap : L (u + 1) < g u := by
    change L (u + 1) < greedyRow L c i u
    by_cases h : u < i
    · simpa [greedyRow, h] using hudrop
    · have heq : u = i := by omega
      rw [← heq]
      simp only [greedyRow, lt_irrefl, ite_false, ite_true]
      omega
  let f := movedRow g u t
  have hft : f t = 1 := by simp [f, movedRow, show t ≠ u by omega, hgt]
  have hfstrip (x : Nat) : L (x + 1) ≤ f x ∧ f x ≤ L x := by
    by_cases hx : x = t
    · subst x
      rw [hft, hnext]
      omega
    · by_cases hxu : x = u
      · subst x
        have hup := (hstrip u).2
        simp only [f, movedRow, ite_true, hx, ite_false, Nat.add_zero]
        omega
      · simpa [f, movedRow, hx, hxu] using hstrip x
  have hbala (a : Nat) :
      sumRows f a + (if u < a then 1 else 0) = sumRows g a + (if t < a then 1 else 0) :=
    moved_prefix g (by omega) a
  have hfn : sumRows f n = sumRows g n := by
    have h := hbala n
    simp only [show u < n by omega, show t < n by omega, ite_true] at h
    omega
  refine ⟨f, by simpa only [hft] using Nat.zero_lt_succ 0, hfn, hfstrip, fun a => ?_⟩
  have h := hbala a
  have hgd := hgdom a
  by_cases hua : u < a
  · by_cases hta : t < a
    · simp only [hua, hta, ite_true] at h
      omega
    · simp only [hua, hta, ite_true, ite_false, Nat.add_zero] at h
      /- CP p. 38 counts only prefixes strictly after the donor row.
         With N = 2, k = (1,1,1,1), λ = (2,1,1), the move from
         (2,1) to (1,1,1) changes prefix 1 itself. Lemma 7.6 and
         literature-errors.md entry 5 require slack at that prefix too:
         in zero-based row indices precisely u < a ≤ t. -/
      rw [Nat.min_eq_left (show a ≤ n - 1 by omega)]
      by_cases hai : a ≤ i
      · have he : sumRows g a = sumRows L a := (greedy_prefix hi a).1 hai
        have hsa := hslack a (by omega) (by omega)
        omega
      · have he : sumRows g a + c = sumRows L (a + 1) :=
          (greedy_prefix hi a).2 (by omega)
        have hsa := hslack (a + 1) (by omega) (by omega)
        rw [prefix_succ b] at hsa
        have hca := hsmall a (by omega)
        omega
  · have hta : ¬ t < a := by omega
    simp only [hua, hta, ite_false, Nat.add_zero] at h
    omega

end SortedStrip

theorem SortedHorizontalStripPredecessor : (
∀ (N n : Nat) (_ : 2 ≤ N),
  let r := N + 1
  ∀ (_ : r < n) (k : Fin n → Nat),
    let blockSize := fun i : Nat => if h : i < n then k ⟨i, h⟩ else 0
    let blockPrefix := fun a : Nat => Finset.sum (Finset.range a) blockSize
    let rowPrefix := fun (shape : YoungDiagram) (a : Nat) =>
      Finset.sum (Finset.range a) (YoungDiagram.rowLen shape)
    ∀ (_ : Antitone k) (_ : ∀ i : Fin n, 0 < k i) (lam : YoungDiagram),
      YoungDiagram.card lam = blockPrefix n →
      (∀ a : Nat, blockPrefix a ≤ rowPrefix lam a) →
      r ≤ YoungDiagram.colLen lam 0 →
      ∃ mu : YoungDiagram,
        YoungDiagram.card mu = blockPrefix (n - 1) ∧
        (∀ a : Nat, blockPrefix (Nat.min a (n - 1)) ≤ rowPrefix mu a) ∧
        (∀ i : Nat, YoungDiagram.rowLen lam (i + 1) ≤ YoungDiagram.rowLen mu i ∧
          YoungDiagram.rowLen mu i ≤ YoungDiagram.rowLen lam i) ∧
        Finset.card (YoungDiagram.cells lam \ YoungDiagram.cells mu) = blockSize (n - 1) ∧
        r ≤ YoungDiagram.colLen mu 0
) :=
(by
  intro N n hN r hrn k b bp rp hk hpos lam hcard hdom hheight
  change N + 1 < n at hrn
  change N + 1 ≤ lam.colLen 0 at hheight
  change lam.card = SortedStrip.sumRows b n at hcard
  change ∀ a, SortedStrip.sumRows b a ≤ SortedStrip.sumRows lam.rowLen a at hdom
  obtain ⟨i, _, hi, himax, hzero, hstrip, hgn, hgdom⟩ :=
    SortedStrip.greedyData lam n k (by omega) hk hpos hcard hdom
  let g := SortedStrip.greedyRow lam.rowLen (b (n - 1)) i
  have hrows : ∃ f : Nat → Nat, 0 < f N ∧
      SortedStrip.sumRows f n = SortedStrip.sumRows b (n - 1) ∧
      (∀ x, lam.rowLen (x + 1) ≤ f x ∧ f x ≤ lam.rowLen x) ∧
      (∀ a, SortedStrip.sumRows b (min a (n - 1)) ≤ SortedStrip.sumRows f a) := by
    by_cases hg : 0 < g N
    · exact ⟨g, hg, hgn, hstrip, hgdom⟩
    · have hgz : g N = 0 := Nat.eq_zero_of_not_pos hg
      have hLpos : 0 < lam.rowLen N := (SortedStrip.row_pos_iff lam N).mpr hheight
      have hle : lam.rowLen (N + 1) ≤ g N := (hstrip N).1
      have hLzero := Nat.eq_zero_of_le_zero (hle.trans_eq hgz)
      have hheightEq : lam.colLen 0 = N + 1 := by
        apply Nat.le_antisymm _ hheight
        by_contra! hlt
        have hp := (SortedStrip.row_pos_iff lam (N + 1)).mpr hlt
        omega
      have hb (x : Nat) (hx : x < n) : b x = k ⟨x, hx⟩ := dite_eq_left hx
      have hsmall (x : Nat) (hx : x < n) : b (n - 1) ≤ b x := by
        rw [hb _ (by omega), hb _ hx]
        exact hk (show x ≤ n - 1 by omega)
      -- Lemma 7.6: the remaining positive block forces slack at the full
      -- original height, which is N + 1 in the only case requiring repair.
      have hstrict : SortedStrip.sumRows b (N + 1) < SortedStrip.sumRows lam.rowLen (N + 1) := by
        have hbpos : 0 < b (N + 1) := by rw [hb _ hrn]; exact hpos _
        have hsum := SortedStrip.prefix_mono b (show N + 1 + 1 ≤ n by omega)
        rw [SortedStrip.prefix_succ] at hsum
        calc
          SortedStrip.sumRows b (N + 1) < SortedStrip.sumRows b n := by omega
          _ = SortedStrip.sumRows lam.rowLen (N + 1) := by
            rw [← hheightEq, SortedStrip.prefix_card, hcard]
      obtain ⟨f, hfp, hfg, hfs, hfd⟩ :=
        SortedStrip.repairRows (fun _ _ h => lam.rowLen_anti _ _ h) hrn hLpos
          hi himax hsmall hdom hstrict hstrip hgdom hgz
      exact ⟨f, hfp, hfg.trans hgn, hfs, hfd⟩
  obtain ⟨f, hfp, hfn, hfstrip, hfdom⟩ := hrows
  have htotal : SortedStrip.sumRows f n + b (n - 1) = lam.card := by
    rw [hfn, hcard]
    exact (SortedStrip.prefix_last b (by omega)).symm
  obtain ⟨mu, hmu, hmucard, hskew⟩ := SortedStrip.diagramOfStrip lam f hzero hfstrip htotal
  rw [← hmu] at hfp hfn hfstrip hfdom hmucard
  exact ⟨mu, hmucard.trans hfn, hfdom, hfstrip, hskew,
    (SortedStrip.row_pos_iff mu N).mp hfp⟩)

#print axioms SortedHorizontalStripPredecessor
#print axioms SortedStrip.greedy
