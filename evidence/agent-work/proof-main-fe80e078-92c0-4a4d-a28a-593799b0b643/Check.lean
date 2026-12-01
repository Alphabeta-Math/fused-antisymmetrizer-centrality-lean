import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

set_option maxHeartbeats 2000000

theorem OneDimensionalIdealNormalization : (
(∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A] [IsSemisimpleRing A]
    (I : Ideal A) [Ideal.IsTwoSided I], Module.finrank K (↥I) = 1 →
    ∀ x : A, x ≠ 0 → Ideal.span ({x} : Set A) = I →
      x ∈ Subring.center A ∧
        ∃ (e : A) (c : K), e ≠ 0 ∧ IsIdempotentElem e ∧ e ∈ Subring.center A ∧
          (∀ f : A, IsIdempotentElem f → f ∈ Subring.center A → f * e = f → f = 0 ∨ f = e) ∧
          c ≠ 0 ∧ x = c • e) ∧
  (let x : MonoidAlgebra Complex (Equiv.Perm (Fin 2)) :=
    1 - MonoidAlgebra.single (Equiv.swap (0 : Fin 2) (1 : Fin 2)) 1
   let I := Ideal.span ({x} : Set (MonoidAlgebra Complex (Equiv.Perm (Fin 2))))
   Ideal.IsTwoSided I ∧ Module.finrank Complex (↥I) = 1 ∧
     x ≠ 0 ∧ x ^ 2 = (2 : Complex) • x ∧ ¬ IsIdempotentElem x)
) :=
(by
  classical
  constructor
  · intro K A _ _ _ _ I _ hdim x hx hxspan
    -- Manuscript §7, p. 7 addresses the claim in arXiv:2001.11372v1,
    -- proof of Proposition 9.5(1), p. 43: “a generator of a one-dimensional
    -- ideal in a semisimple algebra must be a (minimal) central idempotent.”
    -- This endpoint has no numbered portal proof. Choose the idempotent
    -- generator independently of x, then use dimension one to compare them.
    obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
    change e * e = e at he
    have hxI : x ∈ I := hxspan ▸ Ideal.mem_span_singleton_self x
    have heI : e ∈ I := hI.symm ▸ Ideal.mem_span_singleton_self e
    have he0 : e ≠ 0 := by
      intro h
      have hbottom : I = ⊥ := by simpa [h] using hI
      exact hx (by simpa [hbottom] using hxI)
    let v : I := ⟨e, heI⟩
    have hv : v ≠ 0 := fun h => he0 (congrArg Subtype.val h)
    have hline (y : A) (hy : y ∈ I) : ∃ c : K, c • e = y := by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := K) v hv).mp hdim ⟨y, hy⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    have heMul (y : A) (hy : y ∈ I) : e * y = y := by
      obtain ⟨c, rfl⟩ := hline y hy
      rw [mul_smul_comm, he]
    have hMulE (y : A) (hy : y ∈ I) : y * e = y := by
      obtain ⟨c, rfl⟩ := hline y hy
      rw [smul_mul_assoc, he]
    have heComm (a : A) : a * e = e * a := by
      calc
        a * e = e * (a * e) := (heMul _ (I.mul_mem_left a heI)).symm
        _ = (e * a) * e := (mul_assoc _ _ _).symm
        _ = e * a := hMulE _ (I.mul_mem_right a heI)
    obtain ⟨c, hc⟩ := hline x hxI
    have hc0 : c ≠ 0 := by
      intro h
      exact hx (by rw [← hc, h, zero_smul])
    refine ⟨Subring.mem_center_iff.mpr ?_, e, c, he0, he,
      Subring.mem_center_iff.mpr heComm, ?_, hc0, hc.symm⟩
    · intro a
      rw [← hc, mul_smul_comm, smul_mul_assoc, heComm]
    · intro f hf _ hfe
      have hfI : f ∈ I := hfe ▸ I.mul_mem_left f heI
      obtain ⟨d, rfl⟩ := hline f hfI
      change (d • e) * (d • e) = d • e at hf
      have hd : (d * d) • e = d • e := by
        simpa only [smul_mul_assoc, mul_smul_comm, he, smul_smul] using hf
      have hz : (d * d - d) • e = 0 := by rw [sub_smul, hd, sub_self]
      have hprod : d * (d - 1) = 0 := by
        rw [mul_sub, mul_one, (smul_eq_zero.mp hz).resolve_right he0]
      rcases mul_eq_zero.mp hprod with h | h
      · exact Or.inl (by rw [h, zero_smul])
      · exact Or.inr (by rw [sub_eq_zero.mp h, one_smul])
  · -- In CP's setting at q = 1, N = 1, k = (1,1), the sign generator
    -- 1 − s spans the sign ideal and squares to 2(1 − s).
    -- This refutes the stated idempotency of the generator. Scaling by
    -- 1/2 gives the idempotent. Monomial induction also checks centrality
    -- here, in agreement with the conclusion of Proposition 9.5(1).
    let G := Equiv.Perm (Fin 2)
    let B := MonoidAlgebra Complex G
    let s : G := Equiv.swap 0 1
    let t : B := MonoidAlgebra.single s 1
    let x : B := 1 - t
    let I : Ideal B := Ideal.span ({x} : Set B)
    change I.IsTwoSided ∧ Module.finrank Complex I = 1 ∧
      x ≠ 0 ∧ x ^ 2 = (2 : Complex) • x ∧ ¬ IsIdempotentElem x
    have finTwo (i : Fin 2) : i = 0 ∨ i = 1 := by
      fin_cases i <;> simp
    have hs0 : s 0 = 1 := Equiv.swap_apply_left _ _
    have hs1 : s 1 = 0 := Equiv.swap_apply_right _ _
    have hs : s ≠ 1 := by
      intro h
      have h0 := congrArg (fun g : G => g (0 : Fin 2)) h
      rw [hs0] at h0
      exact (by decide : (1 : Fin 2) ≠ 0) h0
    have hperm (g : G) : g = 1 ∨ g = s := by
      have hne : g 0 ≠ g 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (g.injective h)
      rcases finTwo (g 0) with h0 | h0
      · have h1 : g 1 = 1 := (finTwo (g 1)).resolve_left fun h => hne (h0.trans h.symm)
        exact Or.inl (Equiv.ext fun i => (finTwo i).elim
          (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1))
      · have h1 : g 1 = 0 := (finTwo (g 1)).resolve_right fun h => hne (h0.trans h.symm)
        exact Or.inr (Equiv.ext fun i => (finTwo i).elim
          (fun h => h.symm ▸ h0.trans hs0.symm) (fun h => h.symm ▸ h1.trans hs1.symm))
    have ht : t * t = 1 := by
      unfold t
      rw [MonoidAlgebra.single_mul_single, show s * s = 1 from Equiv.swap_mul_self _ _,
        mul_one, ← MonoidAlgebra.one_def]
    have hxcoeff : x.coeff 1 = 1 := by
      change (1 - t).coeff 1 = 1
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_one_one]
      change 1 - Finsupp.single s (1 : Complex) (1 : G) = 1
      rw [Finsupp.single_apply, ite_eq_right hs, sub_zero]
    have hx : x ≠ 0 := by
      intro h
      simp [h] at hxcoeff
    have htx : t * x = -x := by simp [x, mul_sub, ht, neg_sub]
    have hxt : x * t = -x := by simp [x, sub_mul, ht, neg_sub]
    let L := Submodule.span Complex ({x} : Set B)
    have hxL : x ∈ L := Submodule.mem_span_singleton_self x
    have hmul (a : B) : a * x ∈ L ∧ x * a = a * x := by
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        rcases hperm g with rfl | rfl
        · change (1 : B) * x ∈ L ∧ x * 1 = 1 * x
          simp [hxL]
        · change t * x ∈ L ∧ x * t = t * x
          rw [htx, hxt]
          exact ⟨L.neg_mem hxL, rfl⟩
      | add a b ha hb =>
        rw [add_mul, mul_add, ha.2, hb.2]
        exact ⟨L.add_mem ha.1 hb.1, rfl⟩
      | smul c a ha =>
        rw [smul_mul_assoc, mul_smul_comm, ha.2]
        exact ⟨L.smul_mem c ha.1, rfl⟩
    have hline : I.restrictScalars Complex = L := by
      apply le_antisymm
      · intro y hy
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (show y ∈ I from hy)
        exact (hmul a).1
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Ideal.mem_span_singleton_self x)
    have htwo : I.IsTwoSided := by
      constructor
      intro a b ha
      have haL : a ∈ L := hline ▸ (show a ∈ I.restrictScalars Complex from ha)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp haL
      change (c • x) * b ∈ I.restrictScalars Complex
      rw [hline, smul_mul_assoc, (hmul b).2]
      exact L.smul_mem c (hmul b).1
    have hdim : Module.finrank Complex I = 1 := by
      change Module.finrank Complex (I.restrictScalars Complex) = 1
      rw [hline]
      exact finrank_span_singleton hx
    have hsq : x ^ 2 = (2 : Complex) • x := by
      rw [pow_two]
      change (1 - t) * x = _
      rw [sub_mul, one_mul, htx, sub_neg_eq_add, two_smul]
    refine ⟨htwo, hdim, hx, hsq, ?_⟩
    intro hidem
    rw [pow_two] at hsq
    have heq : (2 : Complex) • x = x := hsq.symm.trans hidem
    have hcoef := congrArg (fun y : B => y.coeff (1 : G)) heq
    change ((2 : Complex) • x).coeff 1 = x.coeff 1 at hcoef
    rw [MonoidAlgebra.coeff_smul_apply, hxcoeff, smul_eq_mul, mul_one] at hcoef
    norm_num at hcoef)

#print axioms OneDimensionalIdealNormalization
