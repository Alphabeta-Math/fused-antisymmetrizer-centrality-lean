by
  intro R _ q N r hr k hk m qInteger QP hQP H W cs I samePart J B a Tw D DJ Z F gen K Tensor pure omega
  classical
  let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
  let p := typedCurlPure B
  have ha : ∀ b : B, Commute a b.val := (ParabolicAntisymmetrizer R q N hr k hk hQP).2.2
  have generators : Algebra.adjoin R (Set.range T) = ⊤ :=
    TauCeti.TypeAHeckeAlgebra.adjoin_range_T
  have memDJ (d : W) : d ∈ DJ ↔ D d := by
    simp only [DJ, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Section 2, Equation (7) uses the pair/fixed calculation of Lemma 3.1
  -- before multiplication. Xiao §3.1's complex group-algebra formula is
  -- the classical antecedent. The Hecke pair uses scalar balancing and the
  -- Hecke fixed term uses a generator from the actual parabolic subalgebra.
  have simpleCentral (i : Fin (m - 1)) :
      DJ.sum (fun d => p (T i * Tw d) (Tw d⁻¹)) =
        DJ.sum (fun d => p (Tw d) (Tw d⁻¹ * T i)) := by
    let s := cs.simple i
    let paired := DJ.filter (fun d => D (s * d))
    let fixed := DJ.filter (fun d => ¬ D (s * d))
    let ascends := fun d : W => cs.length (s * d) = cs.length d + 1
    let shorter := paired.filter ascends
    let longer := paired.filter (fun d => ¬ ascends d)
    have flip (d : W) : s * (s * d) = d := cs.simple_mul_simple_cancel_left i
    have flipPaired {d : W} (hd : d ∈ paired) : s * d ∈ paired := by
      obtain ⟨hd, hs⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨(memDJ _).mpr hs, by rw [flip]; exact (memDJ _).mp hd⟩
    have shorterToLonger (d : W) (hd : d ∈ shorter) : s * d ∈ longer := by
      obtain ⟨hd, hlen⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨flipPaired hd, ?_⟩
      change cs.length (s * (s * d)) ≠ cs.length (s * d) + 1
      change cs.length (s * d) = cs.length d + 1 at hlen
      rw [flip, hlen]
      omega
    have longerToShorter (d : W) (hd : d ∈ longer) : s * d ∈ shorter := by
      obtain ⟨hd, hlen⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨flipPaired hd, ?_⟩
      change cs.length (s * (s * d)) = cs.length (s * d) + 1
      rw [flip]
      exact ((cs.length_simple_mul d i).resolve_left hlen).symm
    -- Reuse the local norm proof's finite reindexing of the two-element
    -- orbits, now for each side of the tensor equality.
    have grouped (f : W → typedCurlTensor B) :
        DJ.sum f = shorter.sum (fun d => f d + f (s * d)) + fixed.sum f := by
      have reindex : longer.sum f = shorter.sum (fun d => f (s * d)) := by
        refine Finset.sum_nbij' (fun d => s * d) (fun d => s * d)
          longerToShorter shorterToLonger ?_ ?_ ?_
        · intro d _
          exact flip d
        · intro d _
          exact flip d
        · intro d _
          exact congrArg f (flip d).symm
      calc
        DJ.sum f = paired.sum f + fixed.sum f :=
          (Finset.sum_filter_add_sum_filter_not DJ (fun d => D (s * d)) f).symm
        _ = (shorter.sum f + longer.sum f) + fixed.sum f := by
          rw [Finset.sum_filter_add_sum_filter_not paired ascends f]
        _ = _ := by rw [reindex, Finset.sum_add_distrib]
    let L : W → typedCurlTensor B := fun d => p (T i * Tw d) (Tw d⁻¹)
    let S : W → typedCurlTensor B := fun d => p (Tw d) (Tw d⁻¹ * T i)
    change DJ.sum L = DJ.sum S
    rw [grouped L, grouped S]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
    · intro d hd
      have hasc : cs.length (s * d) = cs.length d + 1 := (Finset.mem_filter.mp hd).2
      obtain ⟨hl, hr'⟩ := typedCurlAscent (q := q) i d hasc
      change T i * Tw d = Tw (s * d) at hl
      change Tw d⁻¹ * T i = Tw ((s * d)⁻¹) at hr'
      have hquad : T i * T i = 1 + ((q : R) - ↑q⁻¹) • T i := by
        have h := ((HeckeStandardBasisMultiplication.{_, 0} R q N hr k hk hQP).1 i).2
        simpa only [pow_two] using h
      change p (T i * Tw d) (Tw d⁻¹) + p (T i * Tw (s * d)) (Tw ((s * d)⁻¹)) =
        p (Tw d) (Tw d⁻¹ * T i) + p (Tw (s * d)) (Tw ((s * d)⁻¹) * T i)
      rw [← hl, ← hr']
      exact typedCurlPair B _ (T i) (Tw d) (Tw d⁻¹) hquad
    · intro d hd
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
      obtain ⟨hl, hr'⟩ := typedCurlAscent (q := q) i d (hlens.trans hlen)
      change T i * Tw d = Tw (s * d) at hl
      change Tw d⁻¹ * T i = Tw ((s * d)⁻¹) at hr'
      have hinv : (d * t)⁻¹ = t * d⁻¹ := by
        rw [mul_inv_rev, show t⁻¹ = t from cs.inv_simple j]
      have hreverseLength : cs.length (t * d⁻¹) = cs.length d⁻¹ + 1 := by
        rw [← hinv, cs.length_inv, cs.length_inv]
        exact hlen
      obtain ⟨hl', hr''⟩ := typedCurlAscent (q := q) j d⁻¹ hreverseLength
      change T j * Tw d⁻¹ = Tw (t * d⁻¹) at hl'
      change Tw (d⁻¹)⁻¹ * T j = Tw ((t * d⁻¹)⁻¹) at hr''
      have hprod : Tw d * T j = Tw (d * t) := by
        rw [← hinv, inv_inv, inv_inv] at hr''
        exact hr''
      have hslideLeft : T i * Tw d = Tw d * T j := by
        rw [hl, heq, hprod]
      have hslideRight : Tw d⁻¹ * T i = T j * Tw d⁻¹ := by
        rw [hr', heq, hinv, hl']
      -- The registered parabolic presentation uses a different coefficient
      -- ring. Native T_mem_parabolic supplies membership in this B.
      let b : B := ⟨T j, TauCeti.TypeAHeckeAlgebra.T_mem_parabolic hj⟩
      change p (T i * Tw d) (Tw d⁻¹) = p (Tw d) (Tw d⁻¹ * T i)
      rw [hslideLeft, hslideRight]
      exact (typedCurlUniversal.{_, _, 0} B).1.2.2 b (Tw d) (Tw d⁻¹)
  exact typedCurlFinish B a ha T generators DJ Tw (fun d => Tw d⁻¹) simpleCentral
