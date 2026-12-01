import FixedTail
import TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching
import TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule
import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import OwnerReuse.PreparedSuppliers
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.MinimalKernelGeneration
import FusedCentrality.SortedHorizontalStripPredecessor
import FusedCentrality.FusedAntisymmetrizerIdentification
import FusedCentrality.ParabolicSymmetrizer

/-
Theorem 1.2 uses Theorem 7.5 at level N+1, then the corrected predecessor
of Lemma 7.6 on the actual fused tower. CP arXiv:2001.11372v1,
Theorem 8.3(3), p. 38, asserts agreement through the plateau end j′.
For N=2, k=(3,2,2,2), λ=(4,4,1), its greedy predecessor is (4,3) and
j′=2. The registered predecessor instead uses μ[j′] ≥ λ[j′+1]+1.
Its correction also counts prefix j′ among the changed prefixes:
for N=2, k=(1,1,1,1), λ=(2,1,1), moving the box changes (2,1) to
(1,1,1), including prefix 1. Apply the compiled predecessor with
its actual dominance, order, cardinality and height hypotheses.

For dominance necessity the compiled height bound applies to each ordinary
prefix restriction after factoring the block projector. This avoids the
need for the negative skew-eigenvector direction of CP Proposition 6.1,
p. 25. Its intermediate consecutive-label assertion fails in the standard
(2,1) tableau with rows (1,2) and (3). The positive horizontal-strip
intertwiner still requires the fixed-tail coordinates and eigenvector.

The finite-stage comparison, matrix extraction, actual Jimbo cutoff
bridges and quotient finish below are local checked support. The explicit
horizontal-strip intertwiner, projector concatenation, and tower induction
remain proof obligations for this endpoint.
-/

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra
open scoped TensorProduct

private theorem stage_block_eq {K : Type} [Field K] (q : Kˣ) (a b : ℕ)
    (x : TypeAHeckeAlgebra K q a) (y : TypeAHeckeAlgebra K q b) :
    (stageEquiv K q (a + b)).symm
      (InfiniteTypeAHeckeAlgebra.blockIncl K q a b
        (TensorProduct.tmul K (stageEquiv K q a x) (stageEquiv K q b y))) =
      castAdd K q a b x * natAdd K q a b y := by
  apply toInfinite_injective K q (a + b)
  rw [toInfinite_stageEquiv_symm_apply, InfiniteTypeAHeckeAlgebra.coe_blockIncl_tmul,
    map_mul, toInfinite_castAdd, toInfinite_natAdd]
  rfl

-- The quotient map in Theorem 1.2 is the action itself on representatives.
private theorem quotient_to_image {K A B : Type} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (ρ : A →ₐ[K] B) (J : TwoSidedIdeal A)
    (hJ : TwoSidedIdeal.ker ρ = J) :
    ∃ f : J.ringCon.Quotient ≃ₐ[K] AlgHom.range ρ,
      ∀ x : A, (f (RingCon.mkₐ K J.ringCon x)).val = ρ x := by
  subst J
  have hcon : (TwoSidedIdeal.ker ρ).ringCon = RingCon.ker ρ.toRingHom :=
    RingCon.ext fun _ _ => Iff.rfl
  rw [hcon]
  exact ⟨RingCon.quotientKerEquivRangeₐ ρ,
    RingCon.coe_quotientKerEquivRangeₐ_mkₐ ρ⟩

end FullKernelProof

namespace FullKernelProof

open scoped BigOperators

-- Theorem 1.2, final paragraph. Compress matrix units on each side before
-- multiplying in the corner. This works for a nonscalar included generator.
private theorem corner_mem_span_of_support
    {K H I : Type} [Field K] [Ring H] [Fintype I]
    {D : I → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (S : H ≃+* (∀ i, Matrix (D i) (D i) K))
    {e : H} (he : IsIdempotentElem e) (X x : he.Corner)
    (hs : ∀ i, S X.val i = 0 → S x.val i = 0) :
    x ∈ TwoSidedIdeal.span ({X} : Set he.Corner) := by
  classical
  let J := TwoSidedIdeal.span ({X} : Set he.Corner)
  have hX : X ∈ J := TwoSidedIdeal.subset_span (Set.mem_singleton X)
  let comp : H →+ he.Corner :=
    { toFun := fun z => ⟨e * z * e, ⟨z, rfl⟩⟩
      map_zero' := Subtype.ext (show e * 0 * e = 0 by simp)
      map_add' := fun z w => Subtype.ext
        (show e * (z + w) * e = e * z * e + e * w * e by rw [mul_add, add_mul]) }
  have hcomp (z : H) (i : I) : S (comp z).val i = S e i * S z i * S e i := by
    change S (e * z * e) i = _
    simp only [map_mul, Pi.mul_apply]
  have habs (z : he.Corner) (i : I) :
      S e i * S z.val i = S z.val i ∧ S z.val i * S e i = S z.val i := by
    obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp z.property
    exact ⟨by rw [← Pi.mul_apply, ← map_mul, hl],
      by rw [← Pi.mul_apply, ← map_mul, hr]⟩
  have hsupp (i : I) (u v : D i) (a : K) (hi : S X.val i ≠ 0) :
      comp (S.symm (Pi.single i (Matrix.single u v a))) ∈ J := by
    obtain ⟨s, t, hst⟩ : ∃ s t, S X.val i s t ≠ 0 := by
      by_contra! h
      exact hi (Matrix.ext h)
    let p := comp (S.symm (Pi.single i (Matrix.single u s (a / S X.val i s t))))
    let q := comp (S.symm (Pi.single i (Matrix.single t v (1 : K))))
    have hEq : p * X * q = comp (S.symm (Pi.single i (Matrix.single u v a))) := by
      apply Subtype.ext
      apply S.injective
      funext j
      change S (p.val * X.val * q.val) j = _
      simp only [map_mul, Pi.mul_apply, p, q, hcomp, RingEquiv.apply_symm_apply]
      by_cases hij : j = i
      · subst j
        simp only [Pi.single_eq_same]
        let E := S e i
        let A := S X.val i
        let L := Matrix.single u s (a / A s t)
        let R := Matrix.single t v (1 : K)
        change E * L * E * A * (E * R * E) = E * Matrix.single u v a * E
        have hLA : E * A = A := (habs X i).1
        have hRA : A * E = A := (habs X i).2
        calc
          _ = E * L * (E * A * E) * R * E := by noncomm_ring
          _ = E * (L * A * R) * E := by
            rw [hLA, hRA]
            noncomm_ring
          _ = _ := by
            dsimp only [L, R]
            rw [Matrix.single_mul_mul_single, mul_one, div_mul_cancel₀ _ hst]
      · simp [Pi.single_eq_of_ne hij]
    rw [← hEq]
    exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hX)
  have hblock (i : I) : comp (S.symm (Pi.single i (S x.val i))) ∈ J := by
    by_cases hi : S X.val i = 0
    · simp [hs i hi, Pi.single_zero]
    rw [Matrix.matrix_eq_sum_single (S x.val i)]
    simp only [← AddMonoidHom.single_apply, map_sum]
    refine J.finsetSum_mem _ _ (fun u _ => J.finsetSum_mem _ _ (fun v _ => ?_))
    simpa only [AddMonoidHom.single_apply] using hsupp i u v (S x.val i u v) hi
  have hsum : (∑ i, comp (S.symm (Pi.single i (S x.val i)))) = x := by
    rw [← map_sum, ← map_sum]
    have hdecomp : (∑ i, Pi.single i (S x.val i)) = S x.val := by
      funext j
      simp [Finset.sum_apply]
    rw [hdecomp, RingEquiv.symm_apply_apply]
    apply Subtype.ext
    change e * x.val * e = x.val
    obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp x.property
    rw [hl, hr]
  rw [← hsum]
  exact J.finsetSum_mem _ _ (fun i _ => hblock i)

end FullKernelProof

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra TauCeti.StandardYoungTableau
open MinimalSpectrum

noncomputable section

private abbrev diagramAction {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    {n : ℕ} {μ : YoungDiagram} (h : n = μ.card) :
    H q n →ₐ[K] Module.End K (StandardYoungTableau μ → K) :=
  (rep q reg μ).comp (AlgEquiv.cast (R := K) (A := H q) h).toAlgHom

private theorem castAdd_zero {K : Type} [Field K] (q : Kˣ) (a : ℕ) (x : H q a) :
    castAdd K q a 0 x = x := by
  apply toInfinite_injective K q a
  exact toInfinite_castAdd (b := 0) x

private theorem castAdd_succ {K : Type} [Field K] (q : Kˣ) (a b : ℕ) (x : H q a) :
    castAdd K q a (b + 1) x = strandIncl K q (a + b) (castAdd K q a b x) := by
  apply toInfinite_injective K q (a + (b + 1))
  change (toInfinite K q (a + (b+1))) (castAdd K q a (b+1) x) =
    (toInfinite K q ((a + b)+1)) (strandIncl K q (a+b) (castAdd K q a b x))
  rw [toInfinite_castAdd, toInfinite_strandIncl, toInfinite_castAdd]

-- For the necessity direction of Theorem 1.2, a nonzero action of a
-- placed prefix has a nonzero summand on a Young subdiagram. Iterating
-- ordinary one-box restriction suffices for this direction.
private theorem prefix_nonzero_on_subdiagram {K : Type} [Field K] (q : Kˣ)
    (reg : Regular q) (a b : ℕ) (x : H q a) (μ : YoungDiagram) (hm : a+b = μ.card)
    (hx : diagramAction q reg hm (castAdd K q a b x) ≠ 0) :
    ∃ ν : YoungDiagram, ν ≤ μ ∧
      ∃ hn : a = ν.card, diagramAction q reg hn x ≠ 0 := by
  classical
  induction b generalizing μ with
  | zero =>
    rw [castAdd_zero] at hx
    exact ⟨μ, le_rfl, hm, hx⟩
  | succ b ih =>
    rw [castAdd_succ] at hx
    have hcorner :
        ∃ c : {c : ℕ × ℕ // c ∈ μ.corners},
          ∃ h : a + b = (μ.erase c.val).card,
            diagramAction q reg h (castAdd K q a b x) ≠ 0 := by
      by_contra! hnone
      apply hx
      apply LinearMap.ext
      intro v
      let E := cornerFunEquiv (R := K) (μ := μ) (by omega)
      obtain ⟨w, rfl⟩ := E.surjective v
      have hM (c : {c : ℕ × ℕ // c ∈ μ.corners}) :
          ∃ h : a + b = (μ.erase c.val).card,
            diagramAction q reg h (castAdd K q a b x) = 0 := by
        have hc := (YoungDiagram.mem_corners.mp c.property).card_erase
        have hord : a+b = (μ.erase c.val).card := by omega
        exact ⟨hord, hnone c hord⟩
      have hw :=
        seminormalRep_cast_strandIncl_cornerFunEquiv
          (hμ := fun d hd _ => reg d hd) hm (castAdd K q a b x) w
      change diagramAction q reg hm (strandIncl K q (a+b) (castAdd K q a b x)) (E w) =
        (0 : StandardYoungTableau μ → K)
      change diagramAction q reg hm (strandIncl K q (a+b) (castAdd K q a b x)) (E w) =
        E (fun c => diagramAction q reg (show a+b = (μ.erase c.val).card from by
          have := (YoungDiagram.mem_corners.mp c.property).card_erase
          omega) (castAdd K q a b x) (w c)) at hw
      rw [hw, ← E.map_zero]
      apply congrArg E
      funext c
      obtain ⟨hc, h0⟩ := hM c
      change diagramAction q reg hc (castAdd K q a b x) (w c) = 0
      rw [h0, LinearMap.zero_apply]
    obtain ⟨c, hc, h0⟩ := hcorner
    obtain ⟨ν, hν, hn, hνx⟩ := ih (μ.erase c.val) hc h0
    exact ⟨ν, hν.trans (YoungDiagram.erase_le μ c.val), hn, hνx⟩

end
end FullKernelProof

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum
open scoped BigOperators

open private prefix_card prefix_stable row_zero from FusedCentrality.SortedHorizontalStripPredecessor

private noncomputable abbrev weightedBlocks {K : Type} [Field K] (q : Kˣ)
    {c : ℕ} (k : Fin c → ℕ) : H q (∑ i, k i) :=
  letI : Fintype (fiberSubgroup (blockColour k)) := Fintype.ofFinite _
  ∑ p : fiberSubgroup (blockColour k),
    (q : K) ^ (permCoxeterSystem (∑ i, k i)).length p.val •
      Tw q (permCoxeterSystem (∑ i, k i)) p.val

-- Lemma 7.6's dominance premise from the actual prefix projectors.
-- An ordinary restriction summand on which the prefix acts has height
-- at most the number of prefix blocks, by the compiled Jimbo word-ideal
-- height bound. Containment in the final diagram bounds its row sum.
private theorem row_prefix_of_projector_nonzero {K : Type} [Field K] (q : Kˣ)
    (reg : Regular q) {c : ℕ} (k : Fin c → ℕ) (z : K) (b : ℕ)
    (μ : YoungDiagram) (hm : (∑ i, k i) + b = μ.card)
    (hne : diagramAction q reg hm (castAdd K q (∑ i, k i) b (z • weightedBlocks q k)) ≠ 0) :
    (∑ i, k i) ≤ SortedStrip.sumRows μ.rowLen c := by
  classical
  let a := ∑ i, k i
  let E := z • weightedBlocks q k
  obtain ⟨ν, hν, hn, hnon⟩ := prefix_nonzero_on_subdiagram q reg a b E μ hm hne
  let lam : Nat.Partition a := ν.toPartition hn.symm
  have hshape : YoungDiagram.ofPartition lam = ν := YoungDiagram.ofPartition_toPartition hn.symm
  have htransport (θ : YoungDiagram) (heq : θ = ν) (hc : a = θ.card) :
      diagramAction q reg hc E ≠ 0 := by
    subst θ
    exact hnon
  have hR : LinearMap.range (rho q reg a lam E) ≠ ⊥ := by
    rw [Ne, LinearMap.range_eq_bot]
    exact htransport _ hshape _
  have hheight : ν.colLen 0 ≤ c := by
    have hh := corner_height q reg (blockColour k) (blockColour_parabolic k)
      (blockColour_mono k) E (blockIdempotent_mem_wordIdeal q k z) lam hR
    simpa only [hshape] using hh
  have hrow (i : ℕ) : ν.rowLen i ≤ μ.rowLen i := by
    by_contra! h
    have hcell := YoungDiagram.mem_iff_lt_rowLen.mpr h
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp (hν hcell))
  calc
    a = ν.card := hn
    _ = SortedStrip.sumRows ν.rowLen (ν.colLen 0) := (prefix_card ν).symm
    _ = SortedStrip.sumRows ν.rowLen c :=
      (prefix_stable (f := ν.rowLen) hheight fun i hi => row_zero ν hi).symm
    _ ≤ SortedStrip.sumRows μ.rowLen c := Finset.sum_le_sum (fun i _ => hrow i)

end FullKernelProof

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum
open private matrix_rho from FusedCentrality.MinimalKernelSpectrum

-- Theorem 1.2, propagation. On a shape of height at most N, each
-- ordinary restriction summand still has height at most N.
private theorem placed_jimbo_kernel_zero {K : Type} [Field K] (q : Kˣ)
    (reg : Regular q) (a b N : ℕ) (x : H q a) (hx : jimbo (Fin N) q x = 0)
    (μ : YoungDiagram) (hm : a + b = μ.card) (hheight : μ.colLen 0 ≤ N) :
    diagramAction q reg hm (castAdd K q a b x) = 0 := by
  by_contra h
  obtain ⟨ν, hν, hn, hnon⟩ := prefix_nonzero_on_subdiagram q reg a b x μ hm h
  let lam : Nat.Partition a := ν.toPartition hn.symm
  have hshape : YoungDiagram.ofPartition lam = ν := YoungDiagram.ofPartition_toPartition hn.symm
  have hle : ν.colLen 0 ≤ μ.colLen 0 := by
    by_contra! hl
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp
      (hν (YoungDiagram.mem_iff_lt_colLen.mpr hl)))
  have hS := (MinimalGeneration.jimbo_eq_zero_iff q reg x).mp hx lam
    (hshape ▸ hle.trans hheight)
  have hR : rho q reg a lam x = 0 := by
    rw [← matrix_rho, hS, map_zero]
  have htransport (θ : YoungDiagram) (heq : θ = ν) (hc : a = θ.card) :
      diagramAction q reg hc x ≠ 0 := by
    subst θ
    exact hnon
  exact htransport _ hshape _ hR

end FullKernelProof

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum

open private corner_kernel_iff from FusedCentrality.MinimalKernelGeneration

-- Theorem 1.2, final paragraph. The word-to-tensor conjugacy and the
-- restriction to the idempotent range are handled by the already checked
-- base-level corner bridge. Higher blocks need support, without a scalar
-- action assumption on the included element.
private theorem finish_with_block_support
    {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    (q : Kˣ) (reg : Regular q) {n N : ℕ}
    (L : WordSpace K n N ≃ₗ[K] U)
    (e : H q n) (he : IsIdempotentElem e) [Algebra K he.Corner]
    (ρ : he.Corner →ₐ[K] Module.End K
      (LinearMap.range (L.conjAlgEquiv K (jimbo (Fin N) q e))))
    (hρ : ∀ (x : he.Corner) (v : LinearMap.range (L.conjAlgEquiv K (jimbo (Fin N) q e))),
      ((ρ x) v : U) = L.conjAlgEquiv K (jimbo (Fin N) q x.val) v.val)
    (X : he.Corner)
    (hallowed : ∀ lam : Nat.Partition n, (YoungDiagram.ofPartition lam).colLen 0 ≤ N →
      split q reg n X.val lam = 0)
    (hforbidden : ∀ lam : Nat.Partition n, N < (YoungDiagram.ofPartition lam).colLen 0 →
      split q reg n e lam ≠ 0 → split q reg n X.val lam ≠ 0) :
    let J := TwoSidedIdeal.span ({X} : Set he.Corner)
    TwoSidedIdeal.ker ρ = J ∧
    ∃ f : J.ringCon.Quotient ≃ₐ[K] AlgHom.range ρ,
      ∀ x : he.Corner, (f (RingCon.mkₐ K J.ringCon x)).val = ρ x := by
  classical
  let S := split q reg n
  let J := TwoSidedIdeal.span ({X} : Set he.Corner)
  have hcut (x : he.Corner) : x ∈ TwoSidedIdeal.ker ρ ↔
      ∀ lam : Nat.Partition n, (YoungDiagram.ofPartition lam).colLen 0 ≤ N → S x.val lam = 0 :=
    (corner_kernel_iff (jimbo (Fin N) q) L e he ρ.toRingHom hρ x).trans
      (MinimalGeneration.jimbo_eq_zero_iff q reg x.val)
  have hJ : TwoSidedIdeal.ker ρ = J := by
    apply le_antisymm
    · intro x hx
      apply corner_mem_span_of_support S.toRingEquiv he X x
      intro lam hX
      change S X.val lam = 0 at hX
      change S x.val lam = 0
      by_cases h : (YoungDiagram.ofPartition lam).colLen 0 ≤ N
      · exact (hcut x).mp hx lam h
      · have he0 : S e lam = 0 := by
          by_contra he0
          exact hforbidden lam (Nat.lt_of_not_ge h) he0 hX
        have hmul : S x.val lam * S e lam = S x.val lam := by
          rw [← Pi.mul_apply, ← map_mul, ((Subsemigroup.mem_corner_iff he).mp x.property).2]
        rw [he0, mul_zero] at hmul
        exact hmul.symm
    · apply TwoSidedIdeal.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact (hcut X).mpr hallowed
  exact ⟨hJ, quotient_to_image ρ J hJ⟩

end FullKernelProof

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum
open private corner_kernel_iff from FusedCentrality.MinimalKernelGeneration

-- Theorem 7.5 supplies the base kernel ideal. Its ideal equality implies
-- nonzero generator action in every nonzero forbidden corner block.
private theorem support_of_base_kernel
    {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    (q : Kˣ) (reg : Regular q) {a N : ℕ}
    (L : WordSpace K a N ≃ₗ[K] U)
    (e : H q a) (he : IsIdempotentElem e)
    (ρ : he.Corner →+* Module.End K
      (LinearMap.range (L.conjAlgEquiv K (jimbo (Fin N) q e))))
    (hρ : ∀ (x : he.Corner) (v : LinearMap.range (L.conjAlgEquiv K (jimbo (Fin N) q e))),
      ((ρ x) v : U) = L.conjAlgEquiv K (jimbo (Fin N) q x.val) v.val)
    (X : he.Corner) (hbase : TwoSidedIdeal.span ({X} : Set he.Corner) = TwoSidedIdeal.ker ρ)
    (lam : Nat.Partition a) (hN : N < (YoungDiagram.ofPartition lam).colLen 0)
    (he0 : split q reg a e lam ≠ 0) :
    split q reg a X.val lam ≠ 0 := by
  classical
  let S := split q reg a
  let oneBlock : (b : Nat.Partition a) → Matrix (Tableau a b) (Tableau a b) K :=
    Pi.single lam 1
  let z : H q a := S.symm oneBlock
  let p : he.Corner := ⟨e * z * e, ⟨z, rfl⟩⟩
  have hp (b : Nat.Partition a) : S p.val b = S e b * S z b * S e b := by
    change S (e * z * e) b = _
    simp only [map_mul, Pi.mul_apply]
  have hz (b : Nat.Partition a) : S z b = oneBlock b := by
    change S (S.symm oneBlock) b = oneBlock b
    rw [S.apply_symm_apply]
  have hp0 : p ∈ TwoSidedIdeal.ker ρ := by
    apply (corner_kernel_iff (jimbo (Fin N) q) L e he ρ hρ p).mpr
    apply (MinimalGeneration.jimbo_eq_zero_iff q reg p.val).mpr
    intro b h
    have hne : b ≠ lam := by
      intro hh
      subst b
      omega
    rw [hp, hz]
    simp only [oneBlock, Pi.single_eq_of_ne hne, mul_zero, zero_mul]
  let f : he.Corner →ₙ+* Matrix (Tableau a lam) (Tableau a lam) K :=
    { toFun := fun u => S u.val lam
      map_mul' := fun u v => by
        change S (u.val * v.val) lam = S u.val lam * S v.val lam
        rw [map_mul, Pi.mul_apply]
      map_zero' := by
        change S 0 lam = 0
        rw [map_zero]
        rfl
      map_add' := fun u v => by
        change S (u.val + v.val) lam = S u.val lam + S v.val lam
        rw [map_add, Pi.add_apply] }
  intro hX
  have hf : X ∈ TwoSidedIdeal.ker f := (TwoSidedIdeal.mem_ker f).mpr hX
  have hJ : TwoSidedIdeal.span ({X} : Set he.Corner) ≤ TwoSidedIdeal.ker f := by
    apply TwoSidedIdeal.span_le.mpr
    intro u hu
    change u ∈ TwoSidedIdeal.ker f
    rw [Set.mem_singleton_iff.mp hu]
    exact hf
  rw [← hbase] at hp0
  have hzero : S p.val lam = 0 := (TwoSidedIdeal.mem_ker f).mp (hJ hp0)
  have hE : S e lam * S e lam = S e lam := by
    rw [← Pi.mul_apply, ← map_mul, he.eq]
  rw [hp, hz] at hzero
  simp only [oneBlock, Pi.single_eq_same, mul_one, hE] at hzero
  exact he0 hzero

end FullKernelProof

namespace FullKernelProof

open TauCeti.TypeAHeckeAlgebra

-- CP Theorem 6.5(3), one-block edge in the manuscript's theorem 1.2.
-- In the pinned function-coordinate convention, the two legal swaps have
-- reciprocal q-trivial ratios. No division by Q - 1 occurs.
private theorem horizontal_swap_ratios {K : Type} [Field K] (Q : K) (hQ : Q ≠ 0)
    (D : ℤ) (hD : 1 < D) (h0 : additiveContent Q D ≠ 0)
    (h1 : additiveContent Q (D + 1) ≠ 0) :
    (seminormalDiag Q (-D) +
      seminormalOffDiag Q (-D) * (additiveContent Q (D + 1) / additiveContent Q D) = Q) ∧
    (seminormalDiag Q D +
      seminormalOffDiag Q D * (additiveContent Q D / additiveContent Q (D + 1)) = Q) := by
  have hrec : additiveContent Q (D + 1) = 1 + Q * additiveContent Q D := by
    rw [add_comm D, additiveContent_add hQ, additiveContent_one_right, zpow_one]
  have hprev : additiveContent Q D = additiveContent Q (D - 1) + Q ^ (D - 1) := by
    simpa only [sub_add_cancel] using additiveContent_add_one Q (D - 1)
  have hpow : Q ^ D = Q ^ (D - 1) * Q := by
    rw [← zpow_add_one₀ hQ, sub_add_cancel]
  constructor
  · rw [seminormalOffDiag_of_lt_neg_one (by omega), one_mul, seminormalDiag_neg hQ, hrec]
    field_simp [h0]
    ring
  · rw [seminormalOffDiag_of_one_lt hD, add_seminormalDiag_mul_seminormalDiag_neg h0,
      seminormalDiag_def]
    field_simp [h0, h1]
    rw [hpow]
    linear_combination -Q * hprev

end FullKernelProof

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum
open scoped BigOperators

open private block_poincare from FusedCentrality.ParabolicSymmetrizer

private abbrev blockNormalizer {K : Type} [Field K] (q : Kˣ)
    {c : ℕ} (k : Fin c → ℕ) : K :=
  ∏ i, ∏ j ∈ Finset.range (k i), ∑ t ∈ Finset.range (j + 1), ((q : K) ^ 2) ^ t

private noncomputable abbrev normalizedBlocks {K : Type} [Field K] (q : Kˣ)
    {c : ℕ} (k : Fin c → ℕ) : H q (∑ i, k i) :=
  (blockNormalizer q k)⁻¹ • weightedBlocks q k

private theorem blockNormalizer_ne_zero {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    {c : ℕ} (k : Fin c → ℕ) : blockNormalizer q k ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  simpa only [additiveContent_natCast] using reg (j + 1) (Nat.succ_pos j)

-- Proposition 6.1 and Theorem 6.5(3) of CP v1, on the horizontal edge
-- needed by the manuscript. The normalized projector fixes common-q
-- eigenvectors by reduced-word independence (Alphabeta Math step 1.1).
private theorem normalizedBlocks_fix {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (q : Kˣ) (reg : Regular q) {c : ℕ} (k : Fin c → ℕ)
    (R : H q (∑ i, k i) →ₐ[K] Module.End K V) (v : V)
    (hv : ∀ i ∈ generatorSet (blockColour k), R (T q i) v = (q : K) • v) :
    R (normalizedBlocks q k) v = v := by
  classical
  let n := ∑ i, k i
  let cs := permCoxeterSystem n
  let J := generatorSet (blockColour k)
  let P := fiberSubgroup (blockColour k)
  let : Fintype P := Fintype.ofFinite P
  have hprod (w : List (Fin (n - 1))) (hw : ∀ i ∈ w, i ∈ J) :
      R ((w.map (T q)).prod) v = (q : K) ^ w.length • v := by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, mul_apply_eq_comp]
      rw [ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)), map_smul,
        hv i (hw i (List.mem_cons_self ..)), smul_smul, pow_succ]
  have hb (p : P) : R (Tw q cs p.val) v = (q : K) ^ cs.length p.val • v := by
    have hp : p.val ∈ cs.parabolic J := (blockColour_parabolic k).symm ▸ p.property
    obtain ⟨w, hred, hw, heq⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hp
    rw [← heq, Tw_wordProd cs hred, hprod w hw, hred.eq]
  have hsum : R (weightedBlocks q k) v = blockNormalizer q k • v := by
    change R (∑ p : P, (q : K) ^ cs.length p.val • Tw q cs p.val) v = _
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_smul,
      ← pow_add, ← two_mul, ← Finset.sum_smul]
    exact congrArg (· • v) (by simpa only [pow_mul] using block_poincare k ((q : K) ^ 2))
  change R ((blockNormalizer q k)⁻¹ • weightedBlocks q k) v = v
  rw [map_smul, LinearMap.smul_apply, hsum, smul_smul,
    inv_mul_cancel₀ (blockNormalizer_ne_zero q reg k), one_smul]

open private weighted_eq_of_parabolic from FusedCentrality.MinimalKernelSpectrum

-- The suffix in Theorem 1.2 may have zero or one block. Use the
-- parabolic square formula with all finite block lists, including empty.
private theorem normalizedBlocks_idempotent {K : Type} [Field K] (q : Kˣ)
    (reg : Regular q) {c : ℕ} (k : Fin c → ℕ) :
    IsIdempotentElem (normalizedBlocks q k) := by
  classical
  let n := ∑ i, k i
  let cs := permCoxeterSystem n
  let J := generatorSet (blockColour k)
  let P := fiberSubgroup (blockColour k)
  let : Fintype ↥(cs.parabolic J) := Fintype.ofFinite _
  let : Fintype P := Fintype.ofFinite P
  let f (S : Subgroup (W n)) : K :=
    letI : Fintype S := Fintype.ofFinite S
    ∑ w : S, (q : K) ^ (2 * cs.length w.val)
  have hscalar : f (cs.parabolic J) = blockNormalizer q k :=
    (congrArg f (blockColour_parabolic k)).trans
      (by simpa only [f, P, cs, pow_mul] using block_poincare k ((q : K) ^ 2))
  have hw : parabolicEigenSum (q := q) cs J (q : K) = weightedBlocks q k :=
    weighted_eq_of_parabolic q _ (blockColour_parabolic k)
  have hsq : weightedBlocks q k * weightedBlocks q k =
      blockNormalizer q k • weightedBlocks q k := by
    rw [← hw, parabolicEigenSum_q_mul_self]
    change f (cs.parabolic J) • _ = _
    rw [hscalar]
  change ((blockNormalizer q k)⁻¹ • weightedBlocks q k) *
    ((blockNormalizer q k)⁻¹ • weightedBlocks q k) =
      (blockNormalizer q k)⁻¹ • weightedBlocks q k
  rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ (blockNormalizer_ne_zero q reg k), mul_one]

end FullKernelProof

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum
open private matrix_rho from FusedCentrality.MinimalKernelSpectrum

private theorem placed_jimbo_kernel_product_zero {K : Type} [Field K] (q : Kˣ)
    (reg : Regular q) (a b N : ℕ) (x : H q a) (y : H q b) (hx : jimbo (Fin N) q x = 0)
    (m : ℕ) (hm : a + b = m) (lam : Nat.Partition m)
    (hheight : (YoungDiagram.ofPartition lam).colLen 0 ≤ N) :
    split q reg m (AlgEquiv.cast (R := K) (A := H q) hm
      (castAdd K q a b x * natAdd K q a b y)) lam = 0 := by
  let μ := YoungDiagram.ofPartition lam
  have h := placed_jimbo_kernel_zero q reg a b N x hx μ
    (hm.trans (YoungDiagram.card_ofPartition lam).symm) hheight
  subst m
  have h' : rho q reg (a + b) lam (castAdd K q a b x) = 0 := h
  apply (Matrix.toLinAlgEquiv' : Matrix (Tableau (a+b) lam) (Tableau (a+b) lam) K ≃ₐ[K] _).injective
  change Matrix.toLin' (split q reg (a + b) (castAdd K q a b x * natAdd K q a b y) lam) =
    Matrix.toLin' 0
  rw [matrix_rho, map_zero, map_mul, h', zero_mul]

private theorem placed_corner_membership {K : Type} [Field K] (q : Kˣ) (a b : ℕ)
    (p x : H q a) (s : H q b) (hs : IsIdempotentElem s)
    (hl : p * x = x) (hr : x * p = x) :
    let E := castAdd K q a b p * natAdd K q a b s
    let Y := castAdd K q a b x * natAdd K q a b s
    E * Y = Y ∧ Y * E = Y := by
  intro E Y
  let P := castAdd K q a b p
  let X := castAdd K q a b x
  let S := natAdd K q a b s
  have hPX : P * X = X := by rw [← map_mul, hl]
  have hXP : X * P = X := by rw [← map_mul, hr]
  have hSS : S * S = S := by rw [← map_mul, hs.eq]
  have rearrange (u v w : H q (a + b)) (hc : Commute v w) :
      (u * w) * (v * w) = (u * v) * (w * w) := by
    calc
      _ = u * (w * v) * w := by noncomm_ring
      _ = u * (v * w) * w := by rw [hc.eq]
      _ = _ := by noncomm_ring
  change (P * S) * (X * S) = X * S ∧ (X * S) * (P * S) = X * S
  constructor
  · rw [rearrange P X S (commute_castAdd_natAdd x s), hPX, hSS]
  · rw [rearrange X P S (commute_castAdd_natAdd p s), hXP, hSS]

end FullKernelProof

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum
open scoped BigOperators

-- Theorem 1.2, first two paragraphs of its proof. A positive branching
-- summand propagates nonzero prefix action after the actual tail projector.
private theorem propagate_nonzero_on_horizontal_edge
    {K : Type} [Field K] (q : Kˣ) (reg : Regular q) (a : ℕ)
    {c : ℕ} (k : Fin c → ℕ) (x : H q a)
    (μ lam : YoungDiagram) (hμ : a = μ.card) (hlam : a + (∑ i, k i) = lam.card)
    (L : (StandardYoungTableau μ → K) →ₗ[K] (StandardYoungTableau lam → K))
    (hinj : Function.Injective L)
    (hprefix : ∀ y : H q a,
      diagramAction q reg hlam (castAdd K q a (∑ i, k i) y) ∘ₗ L =
        L ∘ₗ diagramAction q reg hμ y)
    (htail : ∀ j : Fin ((∑ i, k i) - 1),
      diagramAction q reg hlam (natAdd K q a (∑ i, k i) (T q j)) ∘ₗ L =
        (q : K) • L)
    (hx : diagramAction q reg hμ x ≠ 0) :
    diagramAction q reg hlam (castAdd K q a (∑ i, k i) x *
      natAdd K q a (∑ i, k i) (normalizedBlocks q k)) ≠ 0 := by
  let b := ∑ i, k i
  let R := diagramAction q reg hlam
  let Q := R.comp (natAdd K q a b)
  obtain ⟨v, hv⟩ : ∃ v, diagramAction q reg hμ x v ≠ 0 := by
    by_contra! h
    exact hx (LinearMap.ext fun v => (h v).trans (LinearMap.zero_apply v).symm)
  have hfixed : Q (normalizedBlocks q k) (L v) = L v := by
    apply normalizedBlocks_fix q reg k Q (L v)
    intro j _
    exact LinearMap.congr_fun (htail j) v
  intro hzero
  have hz : R (castAdd K q a b x * natAdd K q a b (normalizedBlocks q k)) (L v) = 0 :=
    LinearMap.congr_fun hzero (L v)
  rw [map_mul, mul_apply_eq_comp] at hz
  change R (castAdd K q a b x) (Q (normalizedBlocks q k) (L v)) = 0 at hz
  rw [hfixed] at hz
  have h := LinearMap.congr_fun (hprefix x) v
  change R (castAdd K q a b x) (L v) = L (diagramAction q reg hμ x v) at h
  apply hv
  apply hinj
  exact h.symm.trans (hz.trans (map_zero L).symm)

end FullKernelProof

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum

-- A precise local obligation for the positive direction of the fused
-- branching step. For dominance necessity use the ordinary restriction
-- and the compiled height bound, so there is no need to formalize the
-- multiplicity or the zero projector criterion for a nonhorizontal tail.
private def horizontalStripIntertwinerTarget : Prop :=
  ∀ {K : Type} [Field K] (q : Kˣ) (reg : Regular q) (a b : ℕ)
    (μ lam : YoungDiagram) (hμ : a = μ.card) (hlam : a + b = lam.card),
    (∀ i : ℕ, lam.rowLen (i + 1) ≤ μ.rowLen i ∧ μ.rowLen i ≤ lam.rowLen i) →
    ∃ L : (StandardYoungTableau μ → K) →ₗ[K] (StandardYoungTableau lam → K),
      Function.Injective L ∧
      (∀ x : H q a, diagramAction q reg hlam (castAdd K q a b x) ∘ₗ L =
        L ∘ₗ diagramAction q reg hμ x) ∧
      (∀ j : Fin (b - 1), diagramAction q reg hlam (natAdd K q a b (T q j)) ∘ₗ L =
        (q : K) • L)

end FullKernelProof

#print axioms FullKernelProof.stage_block_eq
#print axioms FullKernelProof.quotient_to_image
#print axioms FullKernelProof.corner_mem_span_of_support
#print axioms FullKernelProof.prefix_nonzero_on_subdiagram
#print axioms FullKernelProof.row_prefix_of_projector_nonzero
#print axioms FullKernelProof.placed_jimbo_kernel_zero
#print axioms FullKernelProof.finish_with_block_support
#print axioms FullKernelProof.support_of_base_kernel
#print axioms FullKernelProof.horizontal_swap_ratios
#print axioms FullKernelProof.normalizedBlocks_fix
#print axioms FullKernelProof.normalizedBlocks_idempotent
#print axioms FullKernelProof.placed_jimbo_kernel_product_zero
#print axioms FullKernelProof.placed_corner_membership
#print axioms FullKernelProof.propagate_nonzero_on_horizontal_edge
#print axioms FullKernelProof.horizontalStripIntertwinerTarget

namespace FullKernelProof

theorem checkedHorizontalStripIntertwiner : horizontalStripIntertwinerTarget := by
  intro K inst q reg a b μ lam hμ hlam hstrip
  exact FixedTail.horizontalStripIntertwiner q reg a b μ lam hμ hlam hstrip

end FullKernelProof

#print axioms FullKernelProof.checkedHorizontalStripIntertwiner
