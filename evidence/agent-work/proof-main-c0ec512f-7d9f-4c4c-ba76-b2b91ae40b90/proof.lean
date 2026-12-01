by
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
  simp [β, qInteger, hq]
