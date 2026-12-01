import SortedTower
import FullKernelSupportAudit

namespace FullKernelTower

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum
open scoped BigOperators

open private diagramAction weightedBlocks row_prefix_of_projector_nonzero
  blockNormalizer normalizedBlocks propagate_nonzero_on_horizontal_edge
  horizontalStripIntertwinerTarget from FullKernelSupportAudit
open private matrix_rho from FusedCentrality.MinimalKernelSpectrum

noncomputable section

-- State the algebraic split in the carrier of the reviewed total projector.
def ProjectorsSplit {K : Type} [Field K] (q : Kˣ) : Prop :=
  ∀ {n : ℕ} (k : Fin n → ℕ) (s : ℕ) (hs : s ≤ n),
    normalizedBlocks q k =
      placeBlock q (strands_split k hs)
        (normalizedBlocks q (takeBlocks k hs)) (normalizedBlocks q (dropBlocks k hs))

private theorem emptyProjector {K : Type} [Field K] (q : Kˣ) (k : Fin 0 → ℕ) :
    normalizedBlocks q k = (1 : H q (strands k)) := by
  classical
  have hn : strands k = 0 := by simp [strands]
  let P := fiberSubgroup (blockColour k)
  let : Fintype P := Fintype.ofFinite _
  have : Subsingleton (Fin (strands k)) := by rw [hn]; infer_instance
  have : Subsingleton P := inferInstance
  change (blockNormalizer q k)⁻¹ •
    (∑ p : P, (q : K) ^ (permCoxeterSystem (strands k)).length p.val •
      Tw q (permCoxeterSystem (strands k)) p.val) = 1
  rw [Fintype.sum_eq_single (1 : P) (fun p hp => (hp (Subsingleton.elim _ _)).elim)]
  simp [blockNormalizer]

private theorem split_ne_zero_iff {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    {a : ℕ} (lam : YoungDiagram) (h : a = lam.card) (x : H q a) :
    split q reg a x (lam.toPartition h.symm) ≠ 0 ↔ diagramAction q reg h x ≠ 0 := by
  let l : Nat.Partition a := lam.toPartition h.symm
  have hshape : YoungDiagram.ofPartition l = lam := YoungDiagram.ofPartition_toPartition h.symm
  have hr : split q reg a x l ≠ 0 ↔ rho q reg a l x ≠ 0 := by
    rw [← matrix_rho]
    change split q reg a x l ≠ 0 ↔ Matrix.toLinAlgEquiv' (split q reg a x l) ≠ 0
    exact (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).symm
  rw [show lam.toPartition h.symm = l from rfl, hr]
  have he (theta : YoungDiagram) (he : theta = YoungDiagram.ofPartition l)
      (hc : a = theta.card) : rho q reg a l x ≠ 0 ↔ diagramAction q reg hc x ≠ 0 := by
    subst theta
    rfl
  exact he lam hshape.symm h

private theorem placed_left_nonzero {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    {a b m : ℕ} (h : a + b = m) {lam : YoungDiagram} (hlam : m = lam.card)
    (x : H q a) (y : H q b) (he : diagramAction q reg hlam (placeBlock q h x y) ≠ 0) :
    diagramAction q reg (h.trans hlam) (castAdd K q a b x) ≠ 0 := by
  subst m
  intro hx
  change diagramAction q reg hlam (castAdd K q a b x * natAdd K q a b y) ≠ 0 at he
  exact he (by rw [map_mul, hx, zero_mul])

theorem projector_nonzero_implies_visible {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    (hsplit : ProjectorsSplit q) {n : ℕ} (k : Fin n → ℕ) (lam : YoungDiagram)
    (h : strands k = lam.card)
    (hE : diagramAction q reg h (normalizedBlocks q k) ≠ 0) :
    Visible k lam := by
  refine visible_of_placed_prefixes k lam h.symm fun s hs => ?_
  rw [hsplit k s hs] at hE
  exact row_prefix_of_projector_nonzero q reg (takeBlocks k hs)
    (blockNormalizer q (takeBlocks k hs))⁻¹ (strands (dropBlocks k hs)) lam _
    (placed_left_nonzero q reg (strands_split k hs) h _ _ hE)

private theorem edge_step {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    (horiz : horizontalStripIntertwinerTarget) {a c : ℕ} (tail : Fin c → ℕ)
    (x : H q a) (μ lam : YoungDiagram) (hm : a = μ.card)
    (hl : a + strands tail = lam.card) (he : Strip μ lam)
    (hx : diagramAction q reg hm x ≠ 0) :
    diagramAction q reg hl (placeBlock q rfl x (normalizedBlocks q tail)) ≠ 0 := by
  obtain ⟨L, hi, hp, ht⟩ := horiz q reg a (strands tail) μ lam hm hl he
  exact propagate_nonzero_on_horizontal_edge q reg a tail x
    μ lam hm hl L hi hp ht hx

private theorem edge_step_cast {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    (horiz : horizontalStripIntertwinerTarget) {a c m : ℕ} (tail : Fin c → ℕ)
    (x : H q a) (μ lam : YoungDiagram) (hm : a = μ.card)
    (hc : a + strands tail = m) (hl : m = lam.card) (he : Strip μ lam)
    (hx : diagramAction q reg hm x ≠ 0) :
    diagramAction q reg hl (placeBlock q hc x (normalizedBlocks q tail)) ≠ 0 := by
  subst m
  exact edge_step q reg horiz tail x μ lam hm hl he hx

theorem visible_implies_projector_nonzero {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    (hsplit : ProjectorsSplit q) (horiz : horizontalStripIntertwinerTarget)
    {n : ℕ} (k : Fin n → ℕ) (hk : Antitone k) (hpos : ∀ i, 0 < k i)
    (lam : YoungDiagram) (h : Visible k lam) :
    diagramAction q reg h.1.symm (normalizedBlocks q k) ≠ 0 := by
  induction n generalizing lam with
  | zero =>
    rw [emptyProjector, map_one]
    intro hz
    classical
    let t : StandardYoungTableau lam := StandardYoungTableau.rowSuperstandard lam
    have ht := congrFun (LinearMap.congr_fun hz (fun _ => 1)) t
    exact one_ne_zero ht
  | succ n ih =>
    obtain ⟨μ, hm, he⟩ := visible_predecessor k hk hpos lam h
    let l := takeBlocks k (Nat.le_succ n)
    have hx := ih l (take_le k hk _) (take_pos k hpos _) μ hm
    rw [hsplit k n (Nat.le_succ n)]
    exact edge_step_cast q reg horiz (dropBlocks k (Nat.le_succ n)) (normalizedBlocks q l) μ lam hm.1.symm _ h.1.symm he hx


def segment {n : ℕ} (k : Fin n → ℕ) (r t : ℕ) (hrt : r + t ≤ n) : Fin t → ℕ :=
  fun i => k ⟨r + i.val, by omega⟩

theorem segment_total {n : ℕ} (k : Fin n → ℕ) (r t : ℕ) (hrt : r + t ≤ n) :
    strands (takeBlocks k (show r ≤ n by omega)) + strands (segment k r t hrt) =
      strands (takeBlocks k hrt) := by
  exact (Fin.sum_univ_add (takeBlocks k hrt)).symm

theorem segment_take {n : ℕ} (k : Fin n → ℕ) (r t : ℕ) (hrt : r + (t + 1) ≤ n) :
    takeBlocks (segment k r (t + 1) hrt) (Nat.le_succ t) =
      segment k r t (show r + t ≤ n by omega) := rfl

noncomputable def stageX {K : Type} [Field K] (q : Kˣ) {n r : ℕ}
    (k : Fin n → ℕ) (hr : r ≤ n) (X : H q (strands (takeBlocks k hr)))
    (t : ℕ) (hrt : r + t ≤ n) : H q (strands (takeBlocks k hrt)) :=
  placeBlock q (segment_total k r t hrt) X (normalizedBlocks q (segment k r t hrt))

private theorem stageX_zero {K : Type} [Field K] (q : Kˣ) {n r : ℕ}
    (k : Fin n → ℕ) (hr : r ≤ n) (X : H q (strands (takeBlocks k hr)))
    (hr0 : r + 0 ≤ n) : stageX q k hr X 0 hr0 = X := by
  apply toInfinite_injective K q
  rw [stageX, emptyProjector, toInfinite_placeBlock, map_one, map_one, mul_one]
  rfl

theorem stageX_succ {K : Type} [Field K] (q : Kˣ) (hsplit : ProjectorsSplit q)
    {n r : ℕ} (k : Fin n → ℕ) (hr : r ≤ n) (X : H q (strands (takeBlocks k hr)))
    (t : ℕ) (hrt : r + t ≤ n) (hrt' : r + (t + 1) ≤ n) :
    let tail := dropBlocks (segment k r (t + 1) hrt') (Nat.le_succ t)
    let hnext : strands (takeBlocks k hrt) + strands tail =
        strands (takeBlocks k hrt') := by
      have ha := segment_total k r t hrt
      have hb := segment_total k r (t + 1) hrt'
      have hc := strands_split (segment k r (t + 1) hrt') (Nat.le_succ t)
      rw [segment_take] at hc
      dsimp only [tail]
      omega
    stageX q k hr X (t + 1) hrt' =
      placeBlock q hnext (stageX q k hr X t hrt) (normalizedBlocks q tail) := by
  intro tail hnext
  unfold stageX
  have h := hsplit (segment k r (t + 1) hrt') t (Nat.le_succ t)
  rw [h]
  exact (placeBlock_assoc q (segment_total k r t hrt) hnext _ _ X
    (normalizedBlocks q (segment k r t hrt)) (normalizedBlocks q tail)).symm

theorem exact_generator_nonzero_on_forbidden {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    (hsplit : ProjectorsSplit q) (horiz : horizontalStripIntertwinerTarget)
    {n N : ℕ} (hN : 2 ≤ N) (hr : N + 1 ≤ n) (k : Fin n → ℕ)
    (hk : Antitone k) (hpos : ∀ i, 0 < k i)
    (X : H q (strands (takeBlocks k hr)))
    (hbase : ∀ l : Nat.Partition (strands (takeBlocks k hr)),
      N < (YoungDiagram.ofPartition l).colLen 0 →
      split q reg _ (normalizedBlocks q (takeBlocks k hr)) l ≠ 0 →
      split q reg _ X l ≠ 0)
    (t : ℕ) (hrt : N + 1 + t ≤ n) (lam : YoungDiagram)
    (hvis : Visible (takeBlocks k hrt) lam) (hheight : N + 1 ≤ lam.colLen 0) :
    diagramAction q reg hvis.1.symm (stageX q k hr X t hrt) ≠ 0 := by
  induction t generalizing lam with
  | zero =>
    rw [stageX_zero]
    let l := lam.toPartition hvis.1
    have he := visible_implies_projector_nonzero q reg hsplit horiz
      (takeBlocks k hr) (take_le k hk hr) (take_pos k hpos hr) lam hvis
    have hh : N < (YoungDiagram.ofPartition l).colLen 0 := by
      rw [YoungDiagram.ofPartition_toPartition]
      exact hheight
    exact (split_ne_zero_iff q reg lam hvis.1.symm X).1
      (hbase l hh ((split_ne_zero_iff q reg lam hvis.1.symm _).2 he))
  | succ t ih =>
    let u := N + 1 + t
    have hu : u ≤ n := by omega
    let ks := takeBlocks k hrt
    obtain ⟨μ, hm, hedge, hμ⟩ := forbidden_predecessor hN (n := u) (by dsimp [u]; omega) ks
      (take_le k hk hrt) (take_pos k hpos hrt) lam hvis hheight
    rw [take_take] at hm
    rw [stageX_succ q hsplit k hr X t hu hrt]
    exact edge_step_cast q reg horiz _ (stageX q k hr X t hu) μ lam hm.1.symm _
      hvis.1.symm hedge (ih hu μ hm hμ)

end
end FullKernelTower

#print axioms FullKernelTower.projector_nonzero_implies_visible
#print axioms FullKernelTower.visible_implies_projector_nonzero

#print axioms FullKernelTower.stageX_succ
#print axioms FullKernelTower.exact_generator_nonzero_on_forbidden
