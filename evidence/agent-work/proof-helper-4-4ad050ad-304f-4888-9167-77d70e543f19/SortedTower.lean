import FusedCentrality.SortedHorizontalStripPredecessor
import TauCeti.Algebra.TypeAHeckeAlgebra.Embedding

namespace FullKernelTower
open TauCeti TauCeti.TypeAHeckeAlgebra
open scoped BigOperators

def padded {n : ℕ} (k : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then k ⟨i, h⟩ else 0

def takeBlocks {n s : ℕ} (k : Fin n → ℕ) (hs : s ≤ n) : Fin s → ℕ :=
  fun i => k (Fin.castLE hs i)

def dropBlocks {n s : ℕ} (k : Fin n → ℕ) (hs : s ≤ n) : Fin (n - s) → ℕ :=
  fun i => k (Fin.cast (Nat.add_sub_of_le hs) (Fin.natAdd s i))

abbrev strands {n : ℕ} (k : Fin n → ℕ) : ℕ := ∑ i, k i

def Visible {n : ℕ} (k : Fin n → ℕ) (lam : YoungDiagram) : Prop :=
  lam.card = strands k ∧
  ∀ a : ℕ, SortedStrip.sumRows (padded k) a ≤ SortedStrip.sumRows lam.rowLen a

def Strip (μ lam : YoungDiagram) : Prop :=
  ∀ i : ℕ, lam.rowLen (i + 1) ≤ μ.rowLen i ∧ μ.rowLen i ≤ lam.rowLen i

theorem sum_padded_take {n s : ℕ} (k : Fin n → ℕ) (hs : s ≤ n) (a : ℕ) :
    SortedStrip.sumRows (padded (takeBlocks k hs)) a =
      SortedStrip.sumRows (padded k) (min a s) := by
  induction a with
  | zero => simp [SortedStrip.sumRows]
  | succ a ih =>
    by_cases ha : a < s
    · rw [Nat.min_eq_left (show a + 1 ≤ s by omega)]
      unfold SortedStrip.sumRows at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Nat.min_eq_left ha.le]
      rw [padded, dite_eq_left ha, padded, dite_eq_left (ha.trans_le hs)]
      rfl
    · rw [Nat.min_eq_right (show s ≤ a + 1 by omega)]
      unfold SortedStrip.sumRows at ih ⊢
      rw [Finset.sum_range_succ, ih, Nat.min_eq_right (show s ≤ a by omega)]
      simp [padded, ha]

theorem sum_padded_strands {n : ℕ} (k : Fin n → ℕ) :
    SortedStrip.sumRows (padded k) n = strands k := by
  rw [SortedStrip.sumRows, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt

theorem take_strands {n s : ℕ} (k : Fin n → ℕ) (hs : s ≤ n) :
    strands (takeBlocks k hs) = SortedStrip.sumRows (padded k) s := by
  rw [← sum_padded_strands, sum_padded_take, min_self]

theorem strands_split {n s : ℕ} (k : Fin n → ℕ) (hs : s ≤ n) :
    strands (takeBlocks k hs) + strands (dropBlocks k hs) = strands k := by
  let blocks := fun i : Fin (s + (n - s)) => k (Fin.cast (Nat.add_sub_of_le hs) i)
  have hcount := Fin.sum_univ_add blocks
  have hcast := Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_of_le hs)).toEquiv
    blocks k (fun _ => rfl)
  exact hcount.symm.trans hcast

theorem take_take {n s t : ℕ} (k : Fin n → ℕ) (hs : s ≤ n) (ht : t ≤ s) :
    takeBlocks (takeBlocks k hs) ht = takeBlocks k (ht.trans hs) := rfl

theorem take_le {n s : ℕ} (k : Fin n → ℕ) (hk : Antitone k) (hs : s ≤ n) :
    Antitone (takeBlocks k hs) := fun _ _ h => hk h

theorem take_pos {n s : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) (hs : s ≤ n) :
    ∀ i, 0 < takeBlocks k hs i := fun _ => hk _

theorem visible_of_placed_prefixes {n : ℕ} (k : Fin n → ℕ) (lam : YoungDiagram)
    (hcard : lam.card = strands k)
    (hprefix : ∀ (s : ℕ) (hs : s ≤ n),
      strands (takeBlocks k hs) ≤ SortedStrip.sumRows lam.rowLen s) :
    Visible k lam := by
  refine ⟨hcard, fun a => ?_⟩
  have ha : min a n ≤ n := min_le_right _ _
  have h := hprefix (min a n) ha
  rw [take_strands] at h
  have clip := sum_padded_take k (le_refl n) a
  change SortedStrip.sumRows (padded k) a = _ at clip
  rw [clip]
  exact h.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (min_le_left _ _)))

theorem visible_predecessor {n : ℕ} (k : Fin (n + 1) → ℕ)
    (hk : Antitone k) (hpos : ∀ i, 0 < k i) (lam : YoungDiagram) (hlam : Visible k lam) :
    ∃ μ : YoungDiagram, Visible (takeBlocks k (Nat.le_succ n)) μ ∧ Strip μ lam := by
  obtain ⟨μ, hc, hd, he, _⟩ := SortedStrip.greedy (n + 1) k (Nat.succ_pos n) hk hpos lam
    (hlam.1.trans (sum_padded_strands k).symm) hlam.2
  exact ⟨μ, ⟨hc.trans (take_strands k (Nat.le_succ n)).symm,
    fun a => (sum_padded_take k (Nat.le_succ n) a).le.trans (hd a)⟩, he⟩

theorem forbidden_predecessor {n N : ℕ} (hN : 2 ≤ N) (hr : N + 1 ≤ n)
    (k : Fin (n + 1) → ℕ) (hk : Antitone k) (hpos : ∀ i, 0 < k i)
    (lam : YoungDiagram) (hlam : Visible k lam) (hheight : N + 1 ≤ lam.colLen 0) :
    ∃ μ : YoungDiagram, Visible (takeBlocks k (Nat.le_succ n)) μ ∧
      Strip μ lam ∧ N + 1 ≤ μ.colLen 0 := by
  obtain ⟨μ, hc, hd, he, _, hh⟩ := SortedHorizontalStripPredecessor N (n + 1) hN
    (Nat.lt_succ_of_le hr) k hk hpos lam
    (hlam.1.trans (sum_padded_strands k).symm) hlam.2 hheight
  exact ⟨μ, ⟨hc.trans (take_strands k (Nat.le_succ n)).symm,
    fun a => (sum_padded_take k (Nat.le_succ n) a).le.trans (hd a)⟩, he, hh⟩

-- The index is the actual number of prefix blocks. The base is a proof
-- about the exact base element at N+1, and step applies the actual edge lemma.
theorem propagate_along_forbidden_path {n N : ℕ} (hN : 2 ≤ N)
    (hr : N + 1 ≤ n) (k : Fin n → ℕ) (hk : Antitone k) (hpos : ∀ i, 0 < k i)
    (P : ∀ (s : ℕ), s ≤ n → YoungDiagram → Prop)
    (base : ∀ lam, Visible (takeBlocks k hr) lam → N + 1 ≤ lam.colLen 0 → P (N + 1) hr lam)
    (step : ∀ (s : ℕ) (hs : s + 1 ≤ n) (μ lam : YoungDiagram),
      Visible (takeBlocks k ((Nat.le_succ s).trans hs)) μ →
      Visible (takeBlocks k hs) lam →
      Strip μ lam → P s ((Nat.le_succ s).trans hs) μ → P (s + 1) hs lam) :
    ∀ (s : ℕ) (hs : s ≤ n), N + 1 ≤ s → ∀ lam,
      Visible (takeBlocks k hs) lam → N + 1 ≤ lam.colLen 0 → P s hs lam := by
  intro s hs hrs
  induction s, hrs using Nat.le_induction with
  | base => exact base
  | succ s hrs ih =>
    intro lam hlam hh
    have hsn : s ≤ n := (Nat.le_succ s).trans hs
    let ks := takeBlocks k hs
    obtain ⟨μ, hm, he, hμ⟩ := forbidden_predecessor hN hrs ks
      (take_le k hk hs) (take_pos k hpos hs) lam hlam hh
    rw [take_take] at hm
    exact step s hs μ lam hm hlam he (ih hsn μ hm hμ)

theorem strands_succ {n : ℕ} (k : Fin (n+1) → ℕ) :
    strands (takeBlocks k (Nat.le_succ n)) + k (Fin.last n) = strands k := by
  exact (Fin.sum_univ_castSucc k).symm

theorem strands_take_succ {n s : ℕ} (k : Fin n → ℕ) (hs : s + 1 ≤ n) :
    strands (takeBlocks k ((Nat.le_succ s).trans hs)) + k ⟨s, by omega⟩ =
      strands (takeBlocks k hs) :=
  strands_succ (takeBlocks k hs)

section FinitePlacement

variable {K : Type} [Field K] (q : Kˣ)

local notation "H" => TypeAHeckeAlgebra K q

noncomputable def placeBlock {a b m : ℕ} (h : a + b = m) (x : H a) (y : H b) : H m :=
  AlgEquiv.cast (R := K) (A := H) h (castAdd K q a b x * natAdd K q a b y)

theorem toInfinite_cast {a m : ℕ} (h : a = m) (x : H a) :
    toInfinite K q m (AlgEquiv.cast (R := K) (A := H) h x) =
      toInfinite K q a x := by
  subst m
  rfl

theorem toInfinite_placeBlock {a b m : ℕ} (h : a + b = m) (x : H a) (y : H b) :
    toInfinite K q m (placeBlock q h x y) =
      toInfinite K q a x *
        InfiniteTypeAHeckeAlgebra.shift K q a (toInfinite K q b y) := by
  rw [placeBlock, toInfinite_cast, map_mul, toInfinite_castAdd, toInfinite_natAdd]

theorem placeBlock_zero {a : ℕ} (x : H a) : placeBlock q (Nat.add_zero a) x (1 : H 0) = x := by
  apply toInfinite_injective K q a
  rw [toInfinite_placeBlock, map_one, map_one, mul_one]

theorem placeBlock_assoc {a b c d m t : ℕ}
    (hab : a + b = m) (hmc : m + c = t) (hbc : b + c = d) (had : a + d = t)
    (x : H a) (y : H b) (z : H c) :
    placeBlock q hmc (placeBlock q hab x y) z =
      placeBlock q had x (placeBlock q hbc y z) := by
  apply toInfinite_injective K q t
  simp only [toInfinite_placeBlock, map_mul, InfiniteTypeAHeckeAlgebra.shift_shift,
    hab, mul_assoc]

open scoped TensorProduct in
theorem placeBlock_stage {a b m : ℕ} (h : a + b = m) (x : H a) (y : H b) :
    AlgEquiv.cast (R := K) (A := H) h
      ((stageEquiv K q (a + b)).symm
        (InfiniteTypeAHeckeAlgebra.blockIncl K q a b
          (TensorProduct.tmul K (stageEquiv K q a x) (stageEquiv K q b y)))) =
      placeBlock q h x y := by
  subst m
  apply toInfinite_injective K q (a + b)
  rw [toInfinite_cast, toInfinite_stageEquiv_symm_apply,
    InfiniteTypeAHeckeAlgebra.coe_blockIncl_tmul, toInfinite_placeBlock]
  rfl

end FinitePlacement

end FullKernelTower

#print axioms FullKernelTower.visible_of_placed_prefixes
#print axioms FullKernelTower.strands_split
#print axioms FullKernelTower.visible_predecessor
#print axioms FullKernelTower.propagate_along_forbidden_path
#print axioms FullKernelTower.strands_take_succ
#print axioms FullKernelTower.placeBlock_zero
#print axioms FullKernelTower.placeBlock_assoc
#print axioms FullKernelTower.placeBlock_stage
