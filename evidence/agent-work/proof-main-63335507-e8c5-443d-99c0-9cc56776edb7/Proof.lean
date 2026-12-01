by
  intro R _ q N r hr k hk m qInteger QP hQP cs samePart J Hj D DJ Tw c hc norm h
  classical
  let H := TauCeti.TypeAHeckeAlgebra R q m
  let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
  let Y : Equiv.Perm (Fin m) → H := fun d => Tw d * c.val * Tw d⁻¹
  have hnorm : norm = DJ.sum Y := rfl
  have memDJ (d : Equiv.Perm (Fin m)) : d ∈ DJ ↔ D d := by
    simp only [DJ, Finset.mem_filter, Finset.mem_univ, true_and]
  -- The owner's CurlWithCentralizingDot deals with Complex group algebras.
  -- For this Hecke norm over R, the pair calculation supplies the quadratic
  -- correction for the positive lifts in Lemma 3.1.
  have simpleCommutes (i : Fin (m - 1)) : Commute norm (T i) := by
    let s := cs.simple i
    let paired := DJ.filter (fun d => D (s * d))
    let fixed := DJ.filter (fun d => ¬ D (s * d))
    let ascends := fun d : Equiv.Perm (Fin m) => cs.length (s * d) = cs.length d + 1
    let shorter := paired.filter ascends
    let longer := paired.filter (fun d => ¬ ascends d)
    have flip (d : Equiv.Perm (Fin m)) : s * (s * d) = d :=
      cs.simple_mul_simple_cancel_left i
    have flipPaired {d : Equiv.Perm (Fin m)} (hd : d ∈ paired) : s * d ∈ paired := by
      obtain ⟨hd, hs⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨(memDJ _).mpr hs, by rw [flip]; exact (memDJ _).mp hd⟩
    -- Lemma 3.1, first paragraph. Filter by whether left multiplication stays
    -- in DJ, then orient the two-element orbits by Coxeter length.
    have shorterToLonger (d : Equiv.Perm (Fin m)) (hd : d ∈ shorter) :
        s * d ∈ longer := by
      obtain ⟨hd, hlen⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨flipPaired hd, ?_⟩
      change cs.length (s * (s * d)) ≠ cs.length (s * d) + 1
      change cs.length (s * d) = cs.length d + 1 at hlen
      rw [flip, hlen]
      omega
    have longerToShorter (d : Equiv.Perm (Fin m)) (hd : d ∈ longer) :
        s * d ∈ shorter := by
      obtain ⟨hd, hlen⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨flipPaired hd, ?_⟩
      change cs.length (s * (s * d)) = cs.length (s * d) + 1
      rw [flip]
      exact ((cs.length_simple_mul d i).resolve_left hlen).symm
    have reindex : longer.sum Y = shorter.sum (fun d => Y (s * d)) := by
      refine Finset.sum_nbij' (fun d => s * d) (fun d => s * d)
        longerToShorter shorterToLonger ?_ ?_ ?_
      · intro d _
        exact flip d
      · intro d _
        exact flip d
      · intro d _
        exact congrArg Y (flip d).symm
    have sumPairs : paired.sum Y = shorter.sum (fun d => Y d + Y (s * d)) := by
      calc
        paired.sum Y = shorter.sum Y + longer.sum Y :=
          (Finset.sum_filter_add_sum_filter_not paired ascends Y).symm
        _ = shorter.sum (fun d => Y d + Y (s * d)) := by
          rw [reindex, Finset.sum_add_distrib]
    have hquad : T i * T i = 1 + ((q : R) - ↑q⁻¹) • T i := by
      -- Fix the unused target-algebra universe of the presentation theorem.
      have h := ((HeckeStandardBasisMultiplication.{_, 0} R q N hr k hk hQP).1 i).2
      simpa only [pow_two] using h
    have pairCommutes (d : Equiv.Perm (Fin m)) (hd : d ∈ shorter) :
        Commute (Y d + Y (s * d)) (T i) := by
      have hasc : cs.length (s * d) = cs.length d + 1 := (Finset.mem_filter.mp hd).2
      obtain ⟨hl, hr'⟩ := centralRelativeNorm_ascent (q := q) i d hasc
      change T i * Tw d = Tw (s * d) at hl
      change Tw d⁻¹ * T i = Tw ((s * d)⁻¹) at hr'
      have hY : Y (s * d) = T i * Y d * T i := by
        dsimp only [Y]
        rw [← hl, ← hr']
        simp only [mul_assoc]
      rw [hY]
      exact centralRelativeNorm_pair _ _ _ hquad
    have fixedCommutes (d : Equiv.Perm (Fin m)) (hd : d ∈ fixed) :
        Commute (Y d) (T i) := by
      obtain ⟨hd, hfixed⟩ := Finset.mem_filter.mp hd
      obtain ⟨_, hpair, hsame⟩ :=
        RightCosetShuffleDichotomy N hr k hk i d ((memDJ d).mp hd)
      have hSamePart : samePart
          (d.symm (TauCeti.BraidGroup.strand i))
          (d.symm (TauCeti.BraidGroup.strandSucc i)) := by
        by_contra hOther
        exact hfixed (hpair hOther).1
      obtain ⟨j, hj, _, _, heq, hlens, hlen⟩ := hsame hSamePart
      let t := cs.simple j
      change s * d = d * t at heq
      change cs.length (s * d) = cs.length (d * t) at hlens
      change cs.length (d * t) = cs.length d + 1 at hlen
      obtain ⟨hl, hr'⟩ := centralRelativeNorm_ascent (q := q) i d (hlens.trans hlen)
      change T i * Tw d = Tw (s * d) at hl
      change Tw d⁻¹ * T i = Tw ((s * d)⁻¹) at hr'
      have hinv : (d * t)⁻¹ = t * d⁻¹ := by
        rw [mul_inv_rev]
        rw [show t⁻¹ = t from cs.inv_simple j]
      have hreverseLength : cs.length (t * d⁻¹) = cs.length d⁻¹ + 1 := by
        rw [← hinv, cs.length_inv, cs.length_inv]
        exact hlen
      obtain ⟨hl', hr''⟩ := centralRelativeNorm_ascent (q := q) j d⁻¹ hreverseLength
      change T j * Tw d⁻¹ = Tw (t * d⁻¹) at hl'
      change Tw (d⁻¹)⁻¹ * T j = Tw ((t * d⁻¹)⁻¹) at hr''
      have hprod : Tw d * T j = Tw (d * t) := by
        rw [← hinv, inv_inv, inv_inv] at hr''
        exact hr''
      have hslideLeft : T i * Tw d = Tw d * T j := by
        rw [hl, heq, hprod]
      have hslideRight : Tw d⁻¹ * T i = T j * Tw d⁻¹ := by
        rw [hr', heq, hinv, hl']
      -- The registered generic parabolic presentation has different
      -- coefficients. Use the native membership theorem for this Hj.
      let generator : Hj := ⟨T j, TauCeti.TypeAHeckeAlgebra.T_mem_parabolic hj⟩
      have hcj : c.val * T j = T j * c.val :=
        congrArg Subtype.val (hc generator).eq
      show (Tw d * c.val * Tw d⁻¹) * T i = T i * (Tw d * c.val * Tw d⁻¹)
      rw [mul_assoc (Tw d * c.val), hslideRight, ← mul_assoc (Tw d * c.val),
        mul_assoc (Tw d), hcj, ← mul_assoc (Tw d), ← hslideLeft]
      simp only [mul_assoc]
    -- The manuscript sums over orbits. Reindexing the longer finset above
    -- forms the same paired contributions without choosing representatives.
    rw [hnorm, ← Finset.sum_filter_add_sum_filter_not DJ (fun d => D (s * d)) Y]
    change Commute (paired.sum Y + fixed.sum Y) (T i)
    rw [sumPairs]
    exact (Commute.sum_left _ _ _ pairCommutes).add_left
      (Commute.sum_left _ _ _ fixedCommutes)
  -- Alphabeta Math's reduced-word independence proof, step 4.1, uses that
  -- generator words span the presentation. Use the native algebra adjoin
  -- for the last sentence of Lemma 3.1. Its induction includes the central
  -- image of the coefficient ring, sums, and products.
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  have hh : h ∈ Algebra.adjoin R (Set.range T) := by
    change h ∈ Algebra.adjoin R (Set.range (TauCeti.TypeAHeckeAlgebra.T (n := m) q))
    rw [TauCeti.TypeAHeckeAlgebra.adjoin_range_T]
    exact Algebra.mem_top
  refine Algebra.adjoin_induction (p := fun x _ => Commute norm x) ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨i, rfl⟩
    exact simpleCommutes i
  · intro a
    exact (Algebra.commutes a norm).symm
  · intro x y _ _ hx hy
    exact hx.add_right hy
  · intro x y _ _ hx hy
    exact hx.mul_right hy
