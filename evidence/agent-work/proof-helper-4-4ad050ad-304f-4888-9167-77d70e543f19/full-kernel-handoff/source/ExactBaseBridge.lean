import TowerIntegration
import BaseConnectionAudit

namespace FullKernelTower

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum
open scoped BigOperators

open private diagramAction weightedBlocks blockNormalizer normalizedBlocks
  horizontalStripIntertwinerTarget normalizedBlocks_idempotent placed_corner_membership
  placed_jimbo_kernel_product_zero from FullKernelSupportAudit
open private split_ne_zero_iff from TowerIntegration
open private complexRegularity ratFuncRegularity from FusedCentrality.MinimalKernelGeneration

noncomputable section

def fullBaseWord {r : ℕ} (k : Fin r → ℕ) : List (Fin (strands k - 1)) :=
  List.flatMap (fun i : Fin r =>
    List.filter (fun j : Fin (strands k - 1) =>
      decide (i.val ≤ j.val ∧ j.val < Finset.sum (Finset.Iio i) k))
      (List.reverse (List.finRange (strands k - 1)))) (List.finRange r)

def fullBaseGenerator {K : Type} [Field K] (q : Kˣ) {r : ℕ} (k : Fin r → ℕ) :
    H q (strands k) :=
  let a := parabolicEigenSum (q := q) (permCoxeterSystem (strands k))
    {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r} (-((q⁻¹ : Units K) : K))
  let Γ : Units (H q (strands k)) := List.prod (List.map (unitT q) (fullBaseWord k))
  normalizedBlocks q k * (↑Γ : H q (strands k)) * a *
    (↑(Γ⁻¹) : H q (strands k)) * normalizedBlocks q k

private theorem normUnit {K : Type} [Field K] {z : K} (hz : IsUnit z) :
    (↑(hz.unit⁻¹) : K) = z⁻¹ := by
  rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec]

theorem complex_exact_base (q : Complexˣ)
    (hq : (q : Complex) ^ 2 = 1 ∨ ∀ d : ℕ, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1)
    {N : ℕ} (hN : 2 ≤ N) (k : Fin (N + 1) → ℕ) (hk : ∀ i, 0 < k i) :
    jimbo (Fin N) q (fullBaseGenerator q k) = 0 ∧
    ∀ l : Nat.Partition (strands k), N < (YoungDiagram.ofPartition l).colLen 0 →
      split q (complexRegularity q hq) _ (normalizedBlocks q k) l ≠ 0 →
      split q (complexRegularity q hq) _ (fullBaseGenerator q k) l ≠ 0 := by
  simpa only [normUnit, fullBaseGenerator, fullBaseWord, mul_assoc] using
    BaseConnectionAudit.1 q hq N hN k hk

theorem ratFunc_exact_base {N : ℕ} (hN : 2 ≤ N) (k : Fin (N + 1) → ℕ)
    (hk : ∀ i, 0 < k i) :
    let q := Units.mk0 (RatFunc.X : RatFunc Complex) RatFunc.X_ne_zero
    jimbo (Fin N) q (fullBaseGenerator q k) = 0 ∧
    ∀ l : Nat.Partition (strands k), N < (YoungDiagram.ofPartition l).colLen 0 →
      split q ratFuncRegularity _ (normalizedBlocks q k) l ≠ 0 →
      split q ratFuncRegularity _ (fullBaseGenerator q k) l ≠ 0 := by
  simpa only [normUnit, fullBaseGenerator, fullBaseWord, mul_assoc] using
    BaseConnectionAudit.2 N hN k hk

theorem complex_forbidden_stage (q : Complexˣ)
    (hq : (q : Complex) ^ 2 = 1 ∨ ∀ d : ℕ, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1)
    (hsplit : ProjectorsSplit q) (horiz : horizontalStripIntertwinerTarget)
    {n N : ℕ} (hN : 2 ≤ N) (hr : N + 1 ≤ n) (k : Fin n → ℕ)
    (hk : Antitone k) (hpos : ∀ i, 0 < k i)
    (t : ℕ) (hrt : N + 1 + t ≤ n) (lam : YoungDiagram)
    (hvis : Visible (takeBlocks k hrt) lam) (hheight : N + 1 ≤ lam.colLen 0) :
    diagramAction q (complexRegularity q hq) hvis.1.symm
      (stageX q k hr (fullBaseGenerator q (takeBlocks k hr)) t hrt) ≠ 0 :=
  exact_generator_nonzero_on_forbidden q (complexRegularity q hq) hsplit horiz
    hN hr k hk hpos _ (complex_exact_base q hq hN (takeBlocks k hr) (take_pos k hpos hr)).2
    t hrt lam hvis hheight

theorem ratFunc_forbidden_stage
    (hsplit : ProjectorsSplit (Units.mk0 (RatFunc.X : RatFunc Complex) RatFunc.X_ne_zero))
    (horiz : horizontalStripIntertwinerTarget)
    {n N : ℕ} (hN : 2 ≤ N) (hr : N + 1 ≤ n) (k : Fin n → ℕ)
    (hk : Antitone k) (hpos : ∀ i, 0 < k i)
    (t : ℕ) (hrt : N + 1 + t ≤ n) (lam : YoungDiagram)
    (hvis : Visible (takeBlocks k hrt) lam) (hheight : N + 1 ≤ lam.colLen 0) :
    let q := Units.mk0 (RatFunc.X : RatFunc Complex) RatFunc.X_ne_zero
    diagramAction q ratFuncRegularity hvis.1.symm
      (stageX q k hr (fullBaseGenerator q (takeBlocks k hr)) t hrt) ≠ 0 :=
  exact_generator_nonzero_on_forbidden _ ratFuncRegularity hsplit horiz
    hN hr k hk hpos _ (ratFunc_exact_base hN (takeBlocks k hr) (take_pos k hpos hr)).2
    t hrt lam hvis hheight


private theorem top_strands {n r : ℕ} (k : Fin n → ℕ) (hr : r ≤ n) :
    strands (takeBlocks k (Nat.add_sub_of_le hr).le) = strands k := by
  exact Fintype.sum_equiv (Fin.castOrderIso (Nat.add_sub_of_le hr)).toEquiv
    (takeBlocks k (Nat.add_sub_of_le hr).le) k (fun _ => rfl)

theorem stageX_top {K : Type} [Field K] (q : Kˣ) {n r : ℕ} (hr : r ≤ n)
    (k : Fin n → ℕ) (X : H q (strands (takeBlocks k hr))) :
    AlgEquiv.cast (R := K) (A := H q) (top_strands k hr)
      (stageX q k hr X (n-r) (Nat.add_sub_of_le hr).le) =
    placeBlock q (strands_split k hr) X (normalizedBlocks q (dropBlocks k hr)) := by
  apply toInfinite_injective K q
  rw [toInfinite_cast, stageX, toInfinite_placeBlock, toInfinite_placeBlock]
  rfl

open scoped TensorProduct in
theorem stageX_top_reviewed {K : Type} [Field K] (q : Kˣ) {n r : ℕ} (hr : r ≤ n)
    (k : Fin n → ℕ) (X : H q (strands (takeBlocks k hr))) :
    let a := strands (takeBlocks k hr)
    let b := strands (dropBlocks k hr)
    let e := normalizedBlocks q (dropBlocks k hr)
    AlgEquiv.cast (R := K) (A := H q) (top_strands k hr)
      (stageX q k hr X (n-r) (Nat.add_sub_of_le hr).le) =
    AlgEquiv.cast (R := K) (A := H q) (strands_split k hr)
      ((stageEquiv K q (a + b)).symm
        (InfiniteTypeAHeckeAlgebra.blockIncl K q a b
          (TensorProduct.tmul K (stageEquiv K q a X) (stageEquiv K q b e)))) := by
  intro a b e
  rw [placeBlock_stage]
  exact stageX_top q hr k X

private theorem top_visible {n r : ℕ} (k : Fin n → ℕ) (hr : r ≤ n)
    {lam : YoungDiagram} (h : Visible k lam) :
    Visible (takeBlocks k (Nat.add_sub_of_le hr).le) lam := by
  refine ⟨h.1.trans (top_strands k hr).symm, fun a => ?_⟩
  rw [sum_padded_take]
  exact (h.2 _).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono (min_le_left _ _)))

private theorem diagramAction_cast {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    {m n : ℕ} (hmn : m = n) {lam : YoungDiagram} (h : n = lam.card) (x : H q m) :
    diagramAction q reg h (AlgEquiv.cast (R := K) (A := H q) hmn x) =
      diagramAction q reg (hmn.trans h) x := by
  subst n
  rfl

theorem forbidden_block_for_assembly {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    (hsplit : ProjectorsSplit q) (horiz : horizontalStripIntertwinerTarget)
    {n N : ℕ} (hN : 2 ≤ N) (hr : N + 1 ≤ n) (k : Fin n → ℕ)
    (hk : Antitone k) (hpos : ∀ i, 0 < k i)
    (X : H q (strands (takeBlocks k hr)))
    (hbase : ∀ l : Nat.Partition (strands (takeBlocks k hr)),
      N < (YoungDiagram.ofPartition l).colLen 0 →
      split q reg _ (normalizedBlocks q (takeBlocks k hr)) l ≠ 0 →
      split q reg _ X l ≠ 0)
    (l : Nat.Partition (strands k)) (hh : N < (YoungDiagram.ofPartition l).colLen 0)
    (hE : split q reg _ (normalizedBlocks q k) l ≠ 0) :
    split q reg _ (placeBlock q (strands_split k hr) X
      (normalizedBlocks q (dropBlocks k hr))) l ≠ 0 := by
  let lam := YoungDiagram.ofPartition l
  let h : strands k = lam.card := (YoungDiagram.card_ofPartition l).symm
  have hl (x : H q (strands k)) :
      split q reg _ x l ≠ 0 ↔ diagramAction q reg h x ≠ 0 := by
    have he : lam.toPartition h.symm = l := YoungDiagram.toPartition_ofPartition (p := l)
    rw [← he]
    exact split_ne_zero_iff q reg lam h x
  have hvis := top_visible k hr (projector_nonzero_implies_visible q reg hsplit k lam h ((hl _).1 hE))
  have hX := exact_generator_nonzero_on_forbidden q reg hsplit horiz hN hr k hk hpos X hbase
    (n-(N+1)) (Nat.add_sub_of_le hr).le lam hvis hh
  apply (hl _).2
  rw [← stageX_top q hr k X, diagramAction_cast]
  exact hX


theorem block_support_data {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    (hsplit : ProjectorsSplit q) (horiz : horizontalStripIntertwinerTarget)
    {n N : ℕ} (hN : 2 ≤ N) (hr : N + 1 ≤ n) (k : Fin n → ℕ)
    (hk : Antitone k) (hpos : ∀ i, 0 < k i)
    (hx : jimbo (Fin N) q (fullBaseGenerator q (takeBlocks k hr)) = 0)
    (hbase : ∀ l : Nat.Partition (strands (takeBlocks k hr)),
      N < (YoungDiagram.ofPartition l).colLen 0 →
      split q reg _ (normalizedBlocks q (takeBlocks k hr)) l ≠ 0 →
      split q reg _ (fullBaseGenerator q (takeBlocks k hr)) l ≠ 0)
    (he : IsIdempotentElem (normalizedBlocks q k)) :
    ∃ Xn : he.Corner,
      Xn.val = placeBlock q (strands_split k hr)
        (fullBaseGenerator q (takeBlocks k hr)) (normalizedBlocks q (dropBlocks k hr)) ∧
      (∀ l : Nat.Partition (strands k), (YoungDiagram.ofPartition l).colLen 0 ≤ N →
        split q reg _ Xn.val l = 0) ∧
      (∀ l : Nat.Partition (strands k), N < (YoungDiagram.ofPartition l).colLen 0 →
        split q reg _ (normalizedBlocks q k) l ≠ 0 → split q reg _ Xn.val l ≠ 0) := by
  let kp := takeBlocks k hr
  let ks := dropBlocks k hr
  let D := AlgEquiv.cast (R := K) (A := H q) (strands_split k hr)
  let p := normalizedBlocks q kp
  let s := normalizedBlocks q ks
  let x := fullBaseGenerator q kp
  let y := placeBlock q (strands_split k hr) x s
  have hp : IsIdempotentElem p := normalizedBlocks_idempotent q reg kp
  have hs : IsIdempotentElem s := normalizedBlocks_idempotent q reg ks
  have hpx : p * x = x := by
    unfold x fullBaseGenerator
    simp only [p, ← mul_assoc, hp.eq]
  have hxp : x * p = x := by
    unfold x fullBaseGenerator
    rw [mul_assoc _ p p, hp.eq]
  have hc := placed_corner_membership q (strands kp) (strands ks) p x s hs hpx hxp
  have hmem : y ∈ Subsemigroup.corner (normalizedBlocks q k) := by
    apply (Subsemigroup.mem_corner_iff he).2
    rw [hsplit k (N + 1) hr]
    change D (castAdd K q _ _ p * natAdd K q _ _ s) *
        D (castAdd K q _ _ x * natAdd K q _ _ s) = D (castAdd K q _ _ x * natAdd K q _ _ s) ∧
      D (castAdd K q _ _ x * natAdd K q _ _ s) *
        D (castAdd K q _ _ p * natAdd K q _ _ s) = D (castAdd K q _ _ x * natAdd K q _ _ s)
    exact ⟨(map_mul D _ _).symm.trans (congrArg D hc.1),
      (map_mul D _ _).symm.trans (congrArg D hc.2)⟩
  refine ⟨⟨y, hmem⟩, rfl, ?_, ?_⟩
  · intro l hl
    exact placed_jimbo_kernel_product_zero q reg (strands kp) (strands ks) N
      x s hx (strands k) (strands_split k hr) l hl
  · exact forbidden_block_for_assembly q reg hsplit horiz hN hr k hk hpos x hbase

end
end FullKernelTower

#print axioms FullKernelTower.complex_exact_base
#print axioms FullKernelTower.ratFunc_exact_base
#print axioms FullKernelTower.complex_forbidden_stage
#print axioms FullKernelTower.ratFunc_forbidden_stage

#print axioms FullKernelTower.stageX_top_reviewed
#print axioms FullKernelTower.forbidden_block_for_assembly

#print axioms FullKernelTower.block_support_data
