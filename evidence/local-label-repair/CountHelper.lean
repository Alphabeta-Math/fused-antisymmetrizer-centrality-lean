import FusedCentrality.ParabolicLengthAdditiveDecomposition
open scoped BigOperators
set_option maxHeartbeats 2000000

private theorem closedMackey_block_card {r : ℕ} (k : Fin r → ℕ) (i : Fin r) :
    (Finset.univ.filter (fun x : Fin (∑ j, k j) =>
      ((finSigmaFinEquiv (n := k)).symm x).1 = i)).card = k i := by
  classical
  let e := (finSigmaFinEquiv (n := k)).symm
  change (Finset.univ.filter (fun x => (e x).1 = i)).card = k i
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr
    ((e.subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype i))).trans
      (Fintype.card_fin (k i))

private theorem closedMackey_count_properties {r : ℕ} (k : Fin r → ℕ)
    (hrm : r ≤ ∑ j, k j) (w : Equiv.Perm (Fin (∑ j, k j))) :
    let block := fun x : Fin (∑ j, k j) => ((finSigmaFinEquiv (n := k)).symm x).1
    let blocks := fun i => Finset.univ.filter (fun x => block x = i)
    let first := Finset.univ.filter (fun x : Fin (∑ j, k j) => x.val < r)
    let count := fun i => (blocks i ∩ first.map w.toEmbedding).card
    (∀ i, count i ≤ k i) ∧ ∑ i, count i = r := by
  classical
  intro block blocks first count
  constructor
  · intro i
    calc
      count i ≤ (blocks i).card := Finset.card_le_card Finset.inter_subset_left
      _ = k i := closedMackey_block_card k i
  · have hcard : (first.map w.toEmbedding).card = r := by
      rw [Finset.card_map]
      simp only [first, Fin.card_filter_val_lt, Nat.min_eq_right hrm]
    rw [Finset.card_eq_sum_card_fiberwise (f := block) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (block x))] at hcard
    calc
      _ = ∑ i : Fin r, ((first.map w.toEmbedding).filter (fun x => block x = i)).card := by
        apply Finset.sum_congr rfl
        intro i _
        change (blocks i ∩ first.map w.toEmbedding).card =
          ((first.map w.toEmbedding).filter (fun x => block x = i)).card
        apply congrArg Finset.card
        ext x
        simp only [blocks, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact and_comm
      _ = r := hcard
