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
import FusedCentrality.HeckeCanonicalTraceDuality
import FusedCentrality.MinimalKernelSpectrum

set_option maxHeartbeats 2000000

/-
The local declarations for Theorem 1.2 use the checked ProjectorConcat and
HorizontalTailEdge handoffs and the verified tower and assembly source.
The helper module archive is
full-kernel-handoff.tar.gz (SHA-256
0723b608514bdedd9607c1dd1b518d6147f726409b4fb0c0b3971d5601a662ff).
The integrated proof uses only the configured imports and the registered
prerequisites on Lean 4.37.0-rc1. The helper sources are included here as local
declarations so the controller can elaborate them directly.

Theorem 7.5 is applied through MinimalKernelGeneration in both parameter cases.
Its tower-independent Jimbo cutoff uses the actual word action. The corner
connection uses the tensor-basis equivalence and pointwise Fin.rev conjugation
to match CP's colour convention. The base proof uses MinimalKernelSpectrum,
which applies ExactParabolicCompression and thereby the registered
FusedAntisymmetrizerIdentification. The projector proof uses ParabolicSymmetrizer
and reuses HeckeCanonicalTraceDualityProof.blockProduct for disjoint products
of PBW lifts. The exact sorted predecessor and its greedy helper are compiled
in SortedHorizontalStripPredecessor.

Alphabeta Math's reduced-word independence and length-multiplication proof
steps 1.1 and 4.1 guide the reduced-word projector calculation and extension
of the prefix intertwiner from simple generators. The native one-box
restriction is iterated to bound the height of a contributing prefix. The
weighted positive edge is checked directly for the full skew tail. Matrix
units and the algebraic first isomorphism theorem give the conclusion of
Theorem 1.2 and the map on representatives.
https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
-/

section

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
(2,1) tableau with rows (1,2) and (3). The weighted fixed-tail intertwiner supplies the
positive horizontal-strip direction.

The fixed-tail function coordinates use the pinned seminormal generator
formula for each coefficient, including q² = 1. The projection calculation
applies this identity to the actual placed block.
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

end

section

noncomputable section

namespace FullKernelProjector

open TauCeti TauCeti.TypeAHeckeAlgebra Equiv.Perm
open scoped BigOperators TensorProduct

open private blockProduct from FusedCentrality.HeckeCanonicalTraceDuality

abbrev strands {s : ℕ} (k : Fin s → ℕ) := ∑ i, k i
abbrev colour {s : ℕ} (k : Fin s → ℕ) (x : Fin (strands k)) :=
  ((finSigmaFinEquiv (n := k)).symm x).1
abbrev initialBlocks {r d : ℕ} (k : Fin (r+d) → ℕ) (i : Fin r) := k (Fin.castAdd d i)
abbrev suffix {r d : ℕ} (k : Fin (r+d) → ℕ) (i : Fin d) := k (Fin.natAdd r i)

theorem strands_split {r d : ℕ} (k : Fin (r+d) → ℕ) :
    strands (initialBlocks k) + strands (suffix k) = strands k :=
  (Fin.sum_univ_add k).symm

theorem coordinate_prefix {r d : ℕ} (k : Fin (r+d) → ℕ) (i : Fin r)
    (a : Fin (initialBlocks k i)) :
    Fin.cast (strands_split k)
      (Fin.castAdd (strands (suffix k)) (finSigmaFinEquiv (n := initialBlocks k) ⟨i, a⟩)) =
      finSigmaFinEquiv (n := k) ⟨Fin.castAdd d i, a⟩ := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_castAdd, finSigmaFinEquiv_apply]
  rfl

theorem coordinate_suffix {r d : ℕ} (k : Fin (r+d) → ℕ) (i : Fin d)
    (a : Fin (suffix k i)) :
    Fin.cast (strands_split k)
      (Fin.natAdd (strands (initialBlocks k)) (finSigmaFinEquiv (n := suffix k) ⟨i, a⟩)) =
      finSigmaFinEquiv (n := k) ⟨Fin.natAdd r i, a⟩ := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_natAdd, finSigmaFinEquiv_apply]
  rw [Fin.sum_univ_add]
  change _ + (_ + _) = (strands (initialBlocks k) + ∑ j : Fin i.val, (suffix k) (Fin.castLE i.isLt.le j)) + _
  rw [Nat.add_assoc]

theorem colour_prefix {r d : ℕ} (k : Fin (r+d) → ℕ) (x : Fin (strands (initialBlocks k))) :
    colour k (Fin.cast (strands_split k) (Fin.castAdd (strands (suffix k)) x)) =
      Fin.castAdd d (colour (initialBlocks k) x) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (finSigmaFinEquiv (n := initialBlocks k)).surjective x
  unfold colour
  rw [coordinate_prefix, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem colour_suffix {r d : ℕ} (k : Fin (r+d) → ℕ) (x : Fin (strands (suffix k))) :
    colour k (Fin.cast (strands_split k) (Fin.natAdd (strands (initialBlocks k)) x)) =
      Fin.natAdd r (colour (suffix k) x) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (finSigmaFinEquiv (n := suffix k)).surjective x
  unfold colour
  rw [coordinate_suffix, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

abbrev Blocks {s : ℕ} (k : Fin s → ℕ) := fiberSubgroup (colour k)

abbrev splitColour {r d : ℕ} (k : Fin (r+d) → ℕ)
    (x : Fin (strands (initialBlocks k) + strands (suffix k))) :=
  colour k (Fin.cast (strands_split k) x)

theorem split_mem_iff {r d : ℕ} (k : Fin (r+d) → ℕ)
    (v : Equiv.Perm (Fin (strands (initialBlocks k)))) (w : Equiv.Perm (Fin (strands (suffix k)))) :
    finSumPerm v w ∈ fiberSubgroup (splitColour k) ↔
      v ∈ Blocks (initialBlocks k) ∧ w ∈ Blocks (suffix k) := by
  simp only [mem_fiberSubgroup]
  refine ⟨fun H => ⟨fun x => ?_, fun x => ?_⟩, ?_⟩
  · have h := H (Fin.castAdd (strands (suffix k)) x)
    rw [finSumPerm_apply_castAdd] at h
    simp only [splitColour, colour_prefix, Fin.castAdd_inj] at h
    exact h
  · have h := H (Fin.natAdd (strands (initialBlocks k)) x)
    rw [finSumPerm_apply_natAdd] at h
    simp only [splitColour, colour_suffix, Fin.natAdd_inj] at h
    exact h
  · rintro ⟨hv, hw⟩ x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp only [finSumPerm_apply_castAdd, splitColour, colour_prefix, hv]
    · simp only [finSumPerm_apply_natAdd, splitColour, colour_suffix, hw]

theorem strand_in_prefix {r d : ℕ} (k : Fin (r+d) → ℕ)
    (x : Fin (strands (initialBlocks k) + strands (suffix k))) :
    x.val < strands (initialBlocks k) ↔ (splitColour k x).val < r := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · simp only [Fin.val_castAdd, splitColour, colour_prefix, Fin.is_lt]
  · simp only [Fin.val_natAdd, splitColour, colour_suffix, Nat.not_lt.mpr (Nat.le_add_right _ _)]

def splitPerm {r d : ℕ} (k : Fin (r+d) → ℕ) :
    (Blocks (initialBlocks k) × Blocks (suffix k)) ≃ fiberSubgroup (splitColour k) :=
  Equiv.ofBijective
    (fun p => ⟨finSumPerm p.1.val p.2.val, (split_mem_iff k _ _).2 ⟨p.1.property, p.2.property⟩⟩)
    (by
      constructor
      · intro p p' h
        have hpair : (p.1.val, p.2.val) = (p'.1.val, p'.2.val) :=
          finSumPermHom_injective _ _ (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))
      · intro p
        have hcut : p.val ∈ (finSumPermHom (strands (initialBlocks k)) (strands (suffix k))).range :=
          mem_range_finSumPermHom_iff.mpr (fun x => by
            rw [strand_in_prefix k, strand_in_prefix k, mem_fiberSubgroup.mp p.property])
        obtain ⟨⟨v, w⟩, heq⟩ := hcut
        have hm := (split_mem_iff k v w).mp (show finSumPerm v w ∈ _ by rw [show finSumPerm v w = p.val from heq]; exact p.property)
        exact ⟨(⟨v, hm.1⟩, ⟨w, hm.2⟩), Subtype.ext heq⟩)


abbrev H {K : Type} [Field K] (q : Kˣ) (n : ℕ) := TypeAHeckeAlgebra K q n

def weighted {K : Type} [Field K] (q : Kˣ) {a : ℕ} {C : Type} (c : Fin a → C) :
    H q a :=
  letI : Fintype (fiberSubgroup c) := Fintype.ofFinite _
  let cs := permCoxeterSystem a
  ∑ p : fiberSubgroup c, (q : K) ^ cs.length p.val • Tw q cs p.val

theorem cast_weighted {K : Type} [Field K] (q : Kˣ) {a b : ℕ} {C : Type}
    (h : a = b) (c : Fin b → C) :
    AlgEquiv.cast (R := K) (A := H q) h (weighted q (fun x => c (Fin.cast h x))) =
      weighted q c := by
  subst b
  rfl

private theorem weighted_split {K : Type} [Field K] (q : Kˣ) {r d : ℕ}
    (k : Fin (r+d) → ℕ) :
    weighted q (splitColour k) =
      castAdd K q _ _ (weighted q (colour (initialBlocks k))) *
      natAdd K q _ _ (weighted q (colour (suffix k))) := by
  let a := strands (initialBlocks k)
  let b := strands (suffix k)
  let P := Blocks (initialBlocks k)
  let Q := Blocks (suffix k)
  let S := fiberSubgroup (splitColour k)
  let : Fintype P := Fintype.ofFinite P
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype S := Fintype.ofFinite S
  let term (n : ℕ) (w : Equiv.Perm (Fin n)) :=
    (q : K) ^ (permCoxeterSystem n).length w • Tw q (permCoxeterSystem n) w
  change (∑ p : S, term (a+b) p.val) =
    castAdd K q a b (∑ p : P, term a p.val) * natAdd K q a b (∑ p : Q, term b p.val)
  rw [← (splitPerm k).sum_comp (fun p : S => term (a+b) p.val)]
  rw [Fintype.sum_prod_type]
  simp only [map_sum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  change term (a+b) (finSumPerm v.val w.val) =
    castAdd K q a b (term a v.val) * natAdd K q a b (term b w.val)
  simp only [term, permCoxeterSystem_length_finSumPerm, pow_add, map_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, blockProduct]
  rw [mul_comm ((q : K) ^ (permCoxeterSystem a).length v.val)]

abbrev normalizer {K : Type} [Field K] (q : Kˣ)
    {s : ℕ} (k : Fin s → ℕ) : K :=
  ∏ i, ∏ j ∈ Finset.range (k i), ∑ t ∈ Finset.range (j + 1), ((q : K) ^ 2) ^ t

theorem normalizer_split {K : Type} [Field K] (q : Kˣ)
    {r d : ℕ} (k : Fin (r+d) → ℕ) :
    normalizer q k = normalizer q (initialBlocks k) * normalizer q (suffix k) :=
  Fin.prod_univ_add _

abbrev projector {K : Type} [Field K] (q : Kˣ) {s : ℕ}
    (k : Fin s → ℕ) : H q (strands k) :=
  (normalizer q k)⁻¹ • weighted q (colour k)

private theorem projector_split_sum {K : Type} [Field K] (q : Kˣ)
    {r d : ℕ} (k : Fin (r+d) → ℕ)
    (h : strands (initialBlocks k) + strands (suffix k) = strands k) :
    AlgEquiv.cast (R := K) (A := H q) h
      (castAdd K q _ _ (projector q (initialBlocks k)) *
        natAdd K q _ _ (projector q (suffix k))) = projector q k := by
  have hw := (cast_weighted q (strands_split k) (colour k))
  rw [weighted_split q k] at hw
  simp only [projector, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    hw, normalizer_split q k, mul_inv_rev, mul_comm]

abbrev reviewedBlocks {r d n : ℕ} (split : r+d = n) (k : Fin n → ℕ) :=
  fun i : Fin (r+d) => k (Fin.cast split i)

theorem projector_split {K : Type} [Field K] (q : Kˣ) {r d n : ℕ}
    (split : r+d = n) (k : Fin n → ℕ)
    (h : strands (initialBlocks (reviewedBlocks split k)) +
      strands (suffix (reviewedBlocks split k)) = strands k) :
    AlgEquiv.cast (R := K) (A := H q) h
      (castAdd K q _ _ (projector q (initialBlocks (reviewedBlocks split k))) *
        natAdd K q _ _ (projector q (suffix (reviewedBlocks split k)))) = projector q k := by
  subst n
  exact projector_split_sum q k h


end FullKernelProjector

end

end

section

namespace FullKernelProof.FixedTail
open TauCeti TauCeti.TypeAHeckeAlgebra

variable {μ ν : YoungDiagram}

abbrev SkewCell (μ ν : YoungDiagram) := ↥(ν.cells \ μ.cells)

def innerCell (h : μ ≤ ν) (c : ↥μ.cells) : ↥ν.cells := ⟨c.val, h c.property⟩
def outerCell (c : SkewCell μ ν) : ↥ν.cells :=
  ⟨c.val, (Finset.mem_sdiff.mp c.property).1⟩

structure Tail (μ ν : YoungDiagram) (b : ℕ) where
  label : SkewCell μ ν ≃ Fin b
  row_lt : ∀ (c d : SkewCell μ ν), c.val.1 = d.val.1 → c.val.2 < d.val.2 → label c < label d
  col_lt : ∀ (c d : SkewCell μ ν), c.val.1 < d.val.1 → c.val.2 = d.val.2 → label c < label d

@[ext] theorem Tail.ext {b : ℕ} {S T : Tail μ ν b} (h : ∀ c, S.label c = T.label c) :
    S = T := by
  cases S
  cases T
  congr
  exact Equiv.ext h

def HasShape (μ : YoungDiagram) (U : StandardYoungTableau ν) : Prop :=
  ∀ c : ↥ν.cells, c.val ∈ μ ↔ (U c).val < μ.card

private theorem row_lt {δ : YoungDiagram} (U : StandardYoungTableau δ) (c d : ↥δ.cells)
    (hrow : c.val.1 = d.val.1) (hlt : c.val.2 < d.val.2) : U c < U d := by
  obtain ⟨⟨i, j⟩, hc⟩ := c
  obtain ⟨⟨i', j'⟩, hd⟩ := d
  dsimp at hrow hlt
  subst i'
  exact U.row_strict hlt hd

private theorem col_lt {δ : YoungDiagram} (U : StandardYoungTableau δ) (c d : ↥δ.cells)
    (hlt : c.val.1 < d.val.1) (hcol : c.val.2 = d.val.2) : U c < U d := by
  obtain ⟨⟨i, j⟩, hc⟩ := c
  obtain ⟨⟨i', j'⟩, hd⟩ := d
  dsimp at hlt hcol
  subst j'
  exact U.col_strict hlt hd

section
variable {K : Type} [Field K] (q : Kˣ)
  (reg : ∀ d : ℕ, 0 < d → additiveContent ((q : K) ^ 2) d ≠ 0)

private noncomputable abbrev action {a : ℕ} {δ : YoungDiagram} (hc : a = δ.card) :
    TypeAHeckeAlgebra K q a →ₐ[K] Module.End K (StandardYoungTableau δ → K) :=
  (seminormalRep q δ (fun d hd _ => reg d hd)).comp
    (AlgEquiv.cast (R := K) (A := TypeAHeckeAlgebra K q) hc).toAlgHom

private theorem action_T {a : ℕ} {δ : YoungDiagram} (hc : a = δ.card) (i : Fin (a - 1)) :
    action q reg hc (T q i) =
      seminormalRep q δ (fun d hd _ => reg d hd) (T q ⟨i.val, by omega⟩) := by
  subst a
  rfl

end

variable (h : μ ≤ ν) {b : ℕ} (hs : μ.card + b = ν.card)

private def glueLabel (P : StandardYoungTableau μ) (S : Tail μ ν b) (c : ↥ν.cells) :
    Fin ν.card := by
  classical
  exact if hc : c.val ∈ μ then
    ⟨(P ⟨c.val, hc⟩).val, by have := (P ⟨c.val, hc⟩).isLt; omega⟩
  else
    ⟨μ.card + (S.label ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩).val, by
      have := (S.label ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩).isLt
      omega⟩

private theorem glueLabel_inner (P : StandardYoungTableau μ) (S : Tail μ ν b)
    (c : ↥μ.cells) : (glueLabel hs P S (innerCell h c)).val = (P c).val := by
  classical
  simp [glueLabel, innerCell]

private theorem glueLabel_outer (P : StandardYoungTableau μ) (S : Tail μ ν b)
    (c : SkewCell μ ν) :
    (glueLabel hs P S (outerCell c)).val = μ.card + (S.label c).val := by
  classical
  change (glueLabel hs P S ⟨c.val, (Finset.mem_sdiff.mp c.property).1⟩).val = _
  unfold glueLabel
  have hn : c.val ∉ μ := (Finset.mem_sdiff.mp c.property).2
  rw [dite_eq_right hn]

include h in
private theorem glueLabel_bijective (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    Function.Bijective (glueLabel hs P S) := by
  classical
  constructor
  · intro c d he
    have hv := congrArg Fin.val he
    by_cases hc : c.val ∈ μ <;> by_cases hd : d.val ∈ μ
    · simp only [glueLabel, dite_eq_left hc, dite_eq_left hd] at hv
      exact Subtype.ext (congrArg (fun z : ↥μ.cells => z.val) (P.injective (Fin.ext hv)))
    · simp only [glueLabel, dite_eq_left hc, dite_eq_right hd] at hv
      have := (P ⟨c.val, hc⟩).isLt
      omega
    · simp only [glueLabel, dite_eq_right hc, dite_eq_left hd] at hv
      have := (P ⟨d.val, hd⟩).isLt
      omega
    · simp only [glueLabel, dite_eq_right hc, dite_eq_right hd, Nat.add_left_cancel_iff] at hv
      exact Subtype.ext (congrArg (fun z : SkewCell μ ν => z.val) (S.label.injective (Fin.ext hv)))
  · intro k
    by_cases hk : k.val < μ.card
    · obtain ⟨c, hc⟩ := P.surjective ⟨k.val, hk⟩
      exact ⟨innerCell h c, Fin.ext ((glueLabel_inner h hs P S c).trans (congrArg Fin.val hc))⟩
    · let j : Fin b := ⟨k.val - μ.card, by have := k.isLt; omega⟩
      obtain ⟨c, hc⟩ := S.label.surjective j
      refine ⟨outerCell c, Fin.ext ((glueLabel_outer hs P S c).trans ?_)⟩
      have e : (S.label c).val = k.val - μ.card := congrArg Fin.val hc
      omega

private theorem glueLabel_lt (P : StandardYoungTableau μ) (S : Tail μ ν b)
    (c d : ↥ν.cells) (hdown : d.val ∈ μ → c.val ∈ μ)
    (hP : ∀ hc hd, P ⟨c.val, hc⟩ < P ⟨d.val, hd⟩)
    (hS : ∀ hc hd, S.label ⟨c.val, hc⟩ < S.label ⟨d.val, hd⟩) :
    glueLabel hs P S c < glueLabel hs P S d := by
  classical
  by_cases hd : d.val ∈ μ
  · simp only [glueLabel, dite_eq_left hd, dite_eq_left (hdown hd), Fin.lt_def]
    exact hP (hdown hd) hd
  · by_cases hc : c.val ∈ μ
    · simp only [glueLabel, dite_eq_left hc, dite_eq_right hd, Fin.lt_def]
      have := (P ⟨c.val, hc⟩).isLt
      omega
    · simp only [glueLabel, dite_eq_right hc, dite_eq_right hd, Fin.lt_def, Nat.add_lt_add_iff_left]
      exact hS _ _

noncomputable def glue (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    StandardYoungTableau ν where
  toTableau := Equiv.ofBijective (glueLabel hs P S) (glueLabel_bijective h hs P S)
  row_strict' hlt hd := by
    apply glueLabel_lt hs
    · exact μ.up_left_mem le_rfl hlt.le
    · intro ha hb
      exact row_lt P ⟨_, ha⟩ ⟨_, hb⟩ rfl hlt
    · intro ha hb
      exact S.row_lt ⟨_, ha⟩ ⟨_, hb⟩ rfl hlt
  col_strict' hlt hd := by
    apply glueLabel_lt hs
    · exact μ.up_left_mem hlt.le le_rfl
    · intro ha hb
      exact col_lt P ⟨_, ha⟩ ⟨_, hb⟩ hlt rfl
    · intro ha hb
      exact S.col_lt ⟨_, ha⟩ ⟨_, hb⟩ hlt rfl

theorem glue_inner (P : StandardYoungTableau μ) (S : Tail μ ν b) (c : ↥μ.cells) :
    (glue h hs P S (innerCell h c)).val = (P c).val := glueLabel_inner h hs P S c

theorem glue_outer (P : StandardYoungTableau μ) (S : Tail μ ν b) (c : SkewCell μ ν) :
    (glue h hs P S (outerCell c)).val = μ.card + (S.label c).val :=
  glueLabel_outer hs P S c

theorem glue_hasShape (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    HasShape μ (glue h hs P S) := by
  classical
  intro c
  change _ ↔ (glueLabel hs P S c).val < _
  by_cases hc : c.val ∈ μ
  · simp only [hc, true_iff, glueLabel]
    exact (P ⟨c.val, hc⟩).isLt
  · simp [hc, glueLabel]


private theorem tail_ge {U : StandardYoungTableau ν} (hu : HasShape μ U)
    (c : SkewCell μ ν) : μ.card ≤ (U (outerCell c)).val :=
  Nat.le_of_not_lt (fun hl => (Finset.mem_sdiff.mp c.property).2 ((hu _).2 hl))

private def prefixLabel (U : StandardYoungTableau ν) (hu : HasShape μ U) (c : ↥μ.cells) :
    Fin μ.card := ⟨(U (innerCell h c)).val, (hu _).1 c.property⟩

include hs in
noncomputable def extractPrefix (U : StandardYoungTableau ν) (hu : HasShape μ U) :
    StandardYoungTableau μ where
  toTableau := Equiv.ofBijective (prefixLabel h U hu) (by
    constructor
    · intro c d he
      have e : innerCell h c = innerCell h d := U.injective (Fin.ext (congrArg (fun k : Fin μ.card => k.val) he))
      exact Subtype.ext (congrArg (fun z : ↥ν.cells => z.val) e)
    · intro k
      have hk : k.val < ν.card := k.isLt.trans_le (by rw [← hs]; omega)
      obtain ⟨c, hc⟩ := U.surjective ⟨k.val, hk⟩
      have hv : (U c).val = k.val := congrArg Fin.val hc
      exact ⟨⟨c.val, (hu c).2 (hv ▸ k.isLt)⟩, Fin.ext hv⟩)
  row_strict' hlt hd := row_lt U _ _ rfl hlt
  col_strict' hlt hd := col_lt U _ _ hlt rfl

theorem prefix_val (U : StandardYoungTableau ν) (hu : HasShape μ U) (c : ↥μ.cells) :
    (extractPrefix h hs U hu c).val = (U (innerCell h c)).val := rfl

include hs in
private def tailLabel (U : StandardYoungTableau ν) (hu : HasShape μ U)
    (c : SkewCell μ ν) : Fin b :=
  ⟨(U (outerCell c)).val - μ.card, by have := (U (outerCell c)).isLt; have := tail_ge hu c; omega⟩

noncomputable def tail (U : StandardYoungTableau ν) (hu : HasShape μ U) : Tail μ ν b where
  label := Equiv.ofBijective (tailLabel hs U hu) (by
    constructor
    · intro c d he
      have hv := congrArg Fin.val he
      change (U (outerCell c)).val - μ.card = (U (outerCell d)).val - μ.card at hv
      have hc := tail_ge hu c
      have hd := tail_ge hu d
      have e : outerCell c = outerCell d := U.injective (Fin.ext (by omega))
      exact Subtype.ext (congrArg (fun z : ↥ν.cells => z.val) e)
    · intro j
      have hj : μ.card + j.val < ν.card := by have := j.isLt; omega
      obtain ⟨c, hc⟩ := U.surjective ⟨μ.card + j.val, hj⟩
      have hv : (U c).val = μ.card + j.val := congrArg Fin.val hc
      have hn : c.val ∉ μ := fun hm => by have := (hu c).1 hm; omega
      refine ⟨⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hn⟩⟩, Fin.ext ?_⟩
      change (U c).val - μ.card = j.val
      omega)
  row_lt c d hr hj := by
    have hl := Fin.lt_def.mp (row_lt U (outerCell c) (outerCell d) hr hj)
    have hc := tail_ge hu c
    change (U (outerCell c)).val - μ.card < (U (outerCell d)).val - μ.card
    omega
  col_lt c d hi hc := by
    have hl := Fin.lt_def.mp (col_lt U (outerCell c) (outerCell d) hi hc)
    have ha := tail_ge hu c
    change (U (outerCell c)).val - μ.card < (U (outerCell d)).val - μ.card
    omega

theorem tail_val (U : StandardYoungTableau ν) (hu : HasShape μ U) (c : SkewCell μ ν) :
    ((tail hs U hu).label c).val = (U (outerCell c)).val - μ.card := rfl

theorem prefix_glue (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    extractPrefix h hs (glue h hs P S) (glue_hasShape h hs P S) = P := by
  apply StandardYoungTableau.ext
  intro c
  apply Fin.ext
  exact glue_inner h hs P S c

theorem tail_glue (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    tail hs (glue h hs P S) (glue_hasShape h hs P S) = S := by
  apply Tail.ext
  intro c
  apply Fin.ext
  rw [tail_val, glue_outer, Nat.add_sub_cancel_left]

theorem glue_prefix_tail (U : StandardYoungTableau ν) (hu : HasShape μ U) :
    glue h hs (extractPrefix h hs U hu) (tail hs U hu) = U := by
  classical
  apply StandardYoungTableau.ext
  intro c
  apply Fin.ext
  by_cases hc : c.val ∈ μ
  · change (glue h hs _ _ (innerCell h ⟨c.val, hc⟩)).val = _
    rw [glue_inner, prefix_val]
    rfl
  · let d : SkewCell μ ν := ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩
    change (glue h hs _ _ (outerCell d)).val = (U (outerCell d)).val
    rw [glue_outer, tail_val, Nat.add_sub_of_le (tail_ge hu d)]

private def swapLabel (k x : ℕ) : ℕ := if x = k then k + 1 else if x = k + 1 then k else x

private theorem swap_val (U : StandardYoungTableau ν) {k : ℕ} {hk : k + 1 < ν.card}
    (hn : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1) (c : ↥ν.cells) :
    (U.swap k hk hn c).val = swapLabel k (U c).val := by
  rw [StandardYoungTableau.swap_apply, Equiv.swap_apply_def]
  simp only [swapLabel, ← Fin.val_inj]
  split_ifs <;> rfl

private theorem swapLabel_of_lt {a k x : ℕ} (hk : k + 1 < a) (hx : a ≤ x) :
    swapLabel k x = x := by unfold swapLabel; split_ifs <;> omega

private theorem swapLabel_of_ge {a k x : ℕ} (hk : a ≤ k) (hx : x < a) :
    swapLabel k x = x := by unfold swapLabel; split_ifs <;> omega

private theorem swapLabel_lt_iff {a k x : ℕ} (hk : k + 1 < a ∨ a ≤ k) :
    swapLabel k x < a ↔ x < a := by unfold swapLabel; split_ifs <;> omega

private theorem swapLabel_add (a i j : ℕ) :
    swapLabel (a + i) (a + j) = a + swapLabel i j := by
  unfold swapLabel
  split_ifs <;> omega

theorem swap_hasShape_iff (U : StandardYoungTableau ν) {k : ℕ} {hk : k + 1 < ν.card}
    (hn : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1) (hc : k + 1 < μ.card ∨ μ.card ≤ k) :
    HasShape μ (U.swap k hk hn) ↔ HasShape μ U := by
  unfold HasShape
  simp only [swap_val U hn, swapLabel_lt_iff hc]

private theorem distance_of_labels {δ : YoungDiagram} (U : StandardYoungTableau δ) {k : ℕ}
    {hk : k + 1 < δ.card} (c d : ↥δ.cells) (hc : (U c).val = k)
    (hd : (U d).val = k + 1) :
    YoungTableau.axialDistance U.toTableau k hk =
      YoungDiagram.cellContent d.val - YoungDiagram.cellContent c.val :=
  YoungTableau.axialDistance_eq_of_apply_eq U.toTableau (Fin.ext hc) (Fin.ext hd)

theorem glue_prefix_distance (P : StandardYoungTableau μ) (S : Tail μ ν b) {i : ℕ}
    (hi : i + 1 < μ.card) :
    YoungTableau.axialDistance (glue h hs P S).toTableau i (by omega) =
      YoungTableau.axialDistance P.toTableau i hi := by
  obtain ⟨c, hc⟩ := P.surjective ⟨i, by omega⟩
  obtain ⟨d, hd⟩ := P.surjective ⟨i + 1, hi⟩
  have hc' : (P c).val = i := congrArg Fin.val hc
  have hd' : (P d).val = i + 1 := congrArg Fin.val hd
  rw [distance_of_labels _ c d hc' hd']
  exact distance_of_labels _ (innerCell h c) (innerCell h d)
    ((glue_inner h hs P S c).trans hc') ((glue_inner h hs P S d).trans hd')

theorem glue_prefix_swap (P : StandardYoungTableau μ) (S : Tail μ ν b) {i : ℕ}
    (hi : i + 1 < μ.card) (hn : |YoungTableau.axialDistance P.toTableau i hi| ≠ 1) :
    (glue h hs P S).swap i (by omega) (by rwa [glue_prefix_distance h hs P S hi]) =
      glue h hs (P.swap i hi hn) S := by
  classical
  apply StandardYoungTableau.ext
  intro c
  apply Fin.ext
  by_cases hc : c.val ∈ μ
  · change ((glue h hs P S).swap i _ _ (innerCell h ⟨c.val, hc⟩)).val =
      (glue h hs (P.swap i hi hn) S (innerCell h ⟨c.val, hc⟩)).val
    rw [swap_val, glue_inner, glue_inner, swap_val]
  · let d : SkewCell μ ν := ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩
    change ((glue h hs P S).swap i _ _ (outerCell d)).val =
      (glue h hs (P.swap i hi hn) S (outerCell d)).val
    rw [swap_val, glue_outer, glue_outer, swapLabel_of_lt hi (Nat.le_add_right ..)]

def tailDistance (S : Tail μ ν b) (j : ℕ) (hj : j + 1 < b) : ℤ :=
  YoungDiagram.cellContent (S.label.symm ⟨j + 1, hj⟩).val -
    YoungDiagram.cellContent (S.label.symm ⟨j, by omega⟩).val

theorem glue_tail_distance (P : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) :
    YoungTableau.axialDistance (glue h hs P S).toTableau (μ.card + j) (by omega) =
      tailDistance S j hj := by
  let c := S.label.symm ⟨j, by omega⟩
  let d := S.label.symm ⟨j + 1, hj⟩
  have hc : (S.label c).val = j := congrArg Fin.val (S.label.apply_symm_apply _)
  have hd : (S.label d).val = j + 1 := congrArg Fin.val (S.label.apply_symm_apply _)
  apply distance_of_labels _ (outerCell c) (outerCell d)
  · rw [glue_outer, hc]
  · rw [glue_outer, hd, Nat.add_assoc]

noncomputable def tailSwap (P : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) (hn : |tailDistance S j hj| ≠ 1) : Tail μ ν b :=
  have hk : μ.card + j + 1 < ν.card := by omega
  have hn' : |YoungTableau.axialDistance (glue h hs P S).toTableau (μ.card + j) hk| ≠ 1 := by
    rwa [glue_tail_distance h hs P S hj]
  tail hs ((glue h hs P S).swap (μ.card + j) hk hn')
    ((swap_hasShape_iff _ hn' (.inr (Nat.le_add_right ..))).2 (glue_hasShape h hs P S))

private theorem tailSwap_val (P : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) (hn : |tailDistance S j hj| ≠ 1) (c : SkewCell μ ν) :
    ((tailSwap h hs P S hj hn).label c).val = swapLabel j (S.label c).val := by
  unfold tailSwap
  rw [tail_val, swap_val, glue_outer, swapLabel_add, Nat.add_sub_cancel_left]

theorem glue_tail_swap (P P' : StandardYoungTableau μ) (S : Tail μ ν b) {j : ℕ}
    (hj : j + 1 < b) (hn : |tailDistance S j hj| ≠ 1) :
    (glue h hs P S).swap (μ.card + j) (by omega) (by rwa [glue_tail_distance h hs P S hj]) =
      glue h hs P (tailSwap h hs P' S hj hn) := by
  classical
  apply StandardYoungTableau.ext
  intro c
  apply Fin.ext
  by_cases hc : c.val ∈ μ
  · change ((glue h hs P S).swap (μ.card + j) _ _ (innerCell h ⟨c.val, hc⟩)).val =
      (glue h hs P _ (innerCell h ⟨c.val, hc⟩)).val
    rw [swap_val, glue_inner, glue_inner, swapLabel_of_ge (Nat.le_add_right ..) (Fin.isLt _)]
  · let d : SkewCell μ ν := ⟨c.val, Finset.mem_sdiff.mpr ⟨c.property, hc⟩⟩
    change ((glue h hs P S).swap (μ.card + j) _ _ (outerCell d)).val =
      (glue h hs P _ (outerCell d)).val
    rw [swap_val, glue_outer, glue_outer, swapLabel_add, tailSwap_val]


section Action

variable {K : Type} [Field K] (q : Kˣ)
  (reg : ∀ d : ℕ, 0 < d → additiveContent ((q : K) ^ 2) d ≠ 0)

noncomputable def weighted (w : Tail μ ν b → K) :
    (StandardYoungTableau μ → K) →ₗ[K] (StandardYoungTableau ν → K) := by
  classical
  exact {
    toFun := fun f U => if hu : HasShape μ U then w (tail hs U hu) * f (extractPrefix h hs U hu)
      else 0
    map_add' := fun f g => funext fun U => by
      by_cases hu : HasShape μ U <;> simp [hu, mul_add]
    map_smul' := fun r f => funext fun U => by
      by_cases hu : HasShape μ U <;> simp [hu, mul_left_comm] }

theorem weighted_glue (w : Tail μ ν b → K) (f : StandardYoungTableau μ → K)
    (P : StandardYoungTableau μ) (S : Tail μ ν b) :
    weighted h hs w f (glue h hs P S) = w S * f P := by
  classical
  change (if hu : HasShape μ (glue h hs P S) then
      w (tail hs (glue h hs P S) hu) * f (extractPrefix h hs (glue h hs P S) hu) else 0) = _
  rw [dite_eq_left (glue_hasShape h hs P S), prefix_glue, tail_glue]

theorem weighted_zero (w : Tail μ ν b → K) (f : StandardYoungTableau μ → K)
    (U : StandardYoungTableau ν) (hu : ¬ HasShape μ U) :
    weighted h hs w f U = 0 := by
  classical
  exact dite_eq_right hu

theorem weighted_injective (w : Tail μ ν b → K) (S : Tail μ ν b) (hw : w S ≠ 0) :
    Function.Injective (weighted h hs w) := by
  intro f g hef
  funext P
  have e := congrFun hef (glue h hs P S)
  rw [weighted_glue, weighted_glue] at e
  exact mul_left_cancel₀ hw e

private theorem action_weighted_zero (w : Tail μ ν b → K)
    (f : StandardYoungTableau μ → K) (U : StandardYoungTableau ν) (hu : ¬ HasShape μ U)
    (i : Fin (ν.card - 1)) (hi : i.val + 1 < μ.card ∨ μ.card ≤ i.val) :
    seminormalRep q ν (fun d hd _ => reg d hd) (T q i) (weighted h hs w f) U = 0 := by
  rw [seminormalRep_T_apply, weighted_zero h hs w f U hu, mul_zero, zero_add]
  split_ifs with hn
  · rw [mul_zero]
  · have hswap : ¬ HasShape μ (U.swap i (by omega) hn) :=
      mt (swap_hasShape_iff U hn hi).mp hu
    rw [weighted_zero h hs w f _ hswap, mul_zero, mul_zero]

theorem weighted_prefix_generator (w : Tail μ ν b → K) (i : Fin (μ.card - 1)) :
    action q reg hs (castAdd K q μ.card b (T q i)) ∘ₗ weighted h hs w =
      weighted h hs w ∘ₗ action q reg rfl (T q i) := by
  classical
  have hi : i.val + 1 < μ.card := by omega
  apply LinearMap.ext
  intro f
  funext U
  simp only [LinearMap.comp_apply, castAdd_T]
  have hx := action_T q reg hs (Fin.castLE (by omega) i)
  have hy := action_T q reg (δ := μ) rfl i
  rw [hx, hy]
  by_cases hu : HasShape μ U
  · let P := extractPrefix h hs U hu
    let S := tail hs U hu
    rw [← glue_prefix_tail h hs U hu]
    change seminormalRep q ν _ (T q ⟨i.val, by omega⟩) (weighted h hs w f) (glue h hs P S) =
      weighted h hs w (seminormalRep q μ _ (T q i) f) (glue h hs P S)
    rw [weighted_glue, seminormalRep_T_apply, seminormalRep_T_apply, weighted_glue]
    have hd := glue_prefix_distance h hs P S hi
    by_cases hn : |YoungTableau.axialDistance P.toTableau i hi| = 1
    · have hn' : |YoungTableau.axialDistance (glue h hs P S).toTableau i (by omega)| = 1 :=
        (congrArg abs hd).trans hn
      rw [dite_eq_left hn', dite_eq_left hn, hd]
      ring
    · have hn' : |YoungTableau.axialDistance (glue h hs P S).toTableau i (by omega)| ≠ 1 :=
        fun he => hn ((congrArg abs hd).symm.trans he)
      rw [dite_eq_right hn', dite_eq_right hn, glue_prefix_swap h hs P S hi hn, weighted_glue, hd]
      ring
  · rw [weighted_zero h hs w _ U hu]
    exact action_weighted_zero h hs q reg w f U hu _ (.inl hi)

theorem weighted_prefix (w : Tail μ ν b → K) (x : TypeAHeckeAlgebra K q μ.card) :
    action q reg hs (castAdd K q μ.card b x) ∘ₗ weighted h hs w =
      weighted h hs w ∘ₗ action q reg rfl x := by
  have hx : x ∈ Algebra.adjoin K (Set.range (T (n := μ.card) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact weighted_prefix_generator h hs q reg w i
  | algebraMap r =>
    refine LinearMap.ext fun f => ?_
    simp only [AlgHom.commutes, LinearMap.comp_apply, Module.algebraMap_end_apply, map_smul]
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | mul x y _ _ hx hy =>
    simp only [map_mul, Module.End.mul_eq_comp]
    rw [LinearMap.comp_assoc, hy, ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc]

/-- The exact scalar tail equations suffice for the placed tail generator on all tableaux. -/
theorem weighted_tail_generator (w : Tail μ ν b → K)
    (P₀ : StandardYoungTableau μ) (j : Fin (b - 1)) (hj : j.val + 1 < b)
    (hw : ∀ S : Tail μ ν b,
      let d := tailDistance S j hj
      seminormalDiag ((q : K) ^ 2) d * w S +
        (if hn : |d| = 1 then 0 else
          seminormalOffDiag ((q : K) ^ 2) d * w (tailSwap h hs P₀ S hj hn)) =
        (q : K) ^ 2 * w S) :
    action q reg hs (natAdd K q μ.card b (T q j)) ∘ₗ weighted h hs w =
      (q : K) • weighted h hs w := by
  classical
  apply LinearMap.ext
  intro f
  funext U
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, natAdd_T]
  have hx := action_T q reg hs ⟨μ.card + j.val, by omega⟩
  rw [hx]
  by_cases hu : HasShape μ U
  · let P := extractPrefix h hs U hu
    let S := tail hs U hu
    rw [← glue_prefix_tail h hs U hu]
    change seminormalRep q ν _ (T q ⟨μ.card + j.val, by omega⟩)
      (weighted h hs w f) (glue h hs P S) = (q : K) * weighted h hs w f (glue h hs P S)
    rw [seminormalRep_T_apply]
    simp only [weighted_glue]
    have hd := glue_tail_distance h hs P S hj
    have qQ : (↑q⁻¹ : K) * (q : K) ^ 2 = (q : K) := by
      rw [pow_two, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hs' := hw S
    dsimp only at hs'
    by_cases hn : |tailDistance S j hj| = 1
    · have hn' : |YoungTableau.axialDistance (glue h hs P S).toTableau (μ.card + j) (by omega)| = 1 :=
        (congrArg abs hd).trans hn
      rw [dite_eq_left hn, add_zero] at hs'
      rw [dite_eq_left hn', hd, add_zero]
      calc
        _ = ((↑q⁻¹ : K) * (seminormalDiag ((q : K) ^ 2) (tailDistance S j hj) * w S)) * f P := by ring
        _ = _ := by rw [hs', ← mul_assoc (↑q⁻¹ : K), qQ, mul_assoc]
    · have hn' : |YoungTableau.axialDistance (glue h hs P S).toTableau (μ.card + j) (by omega)| ≠ 1 :=
        fun he => hn ((congrArg abs hd).symm.trans he)
      rw [dite_eq_right hn] at hs'
      rw [dite_eq_right hn', glue_tail_swap h hs P P₀ S hj hn, weighted_glue, hd]
      calc
        _ = ((↑q⁻¹ : K) * (seminormalDiag ((q : K) ^ 2) (tailDistance S j hj) * w S +
              seminormalOffDiag ((q : K) ^ 2) (tailDistance S j hj) *
                w (tailSwap h hs P₀ S hj hn))) * f P := by ring
        _ = _ := by rw [hs', ← mul_assoc (↑q⁻¹ : K), qQ, mul_assoc]
  · rw [weighted_zero h hs w _ U hu, mul_zero]
    exact action_weighted_zero h hs q reg w f U hu _ (.inr (Nat.le_add_right ..))

end Action


end FullKernelProof.FixedTail

end

section

/-!
Local support for FullKernelGeneration, the horizontal edge in Theorem 1.2.
The normalized projector uses the reduced-word evaluation from Alphabeta Math,
lem-hh-reduced-word-independence-and-length-multiplication, step 1.1.
-/

namespace FullKernelHorizontalTail

open TauCeti TauCeti.TypeAHeckeAlgebra
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K]

abbrev Regular (q : Kˣ) :=
  ∀ d : ℕ, 0 < d → additiveContent ((q : K) ^ 2) (d : ℤ) ≠ 0

abbrev Interlaces (μ lam : YoungDiagram) :=
  ∀ r : ℕ, lam.rowLen (r + 1) ≤ μ.rowLen r ∧ μ.rowLen r ≤ lam.rowLen r

abbrev Cell (lam : YoungDiagram) := ↥lam.cells

def FitsPrefix (μ : YoungDiagram) {lam : YoungDiagram} (U : StandardYoungTableau lam) : Prop :=
  ∀ c : Cell lam, c.val ∈ μ ↔ (U c).val < μ.card

def CrossRow (μ : YoungDiagram) {lam : YoungDiagram} (p : Cell lam × Cell lam) : Prop :=
  p.1.val ∉ μ ∧ p.2.val ∉ μ ∧ p.1.val.1 < p.2.val.1

def crossRows (μ lam : YoungDiagram) : Finset (Cell lam × Cell lam) := by
  classical
  exact Finset.univ.filter (CrossRow μ)

theorem mem_crossRows {μ lam : YoungDiagram} {p : Cell lam × Cell lam} :
    p ∈ crossRows μ lam ↔ CrossRow μ p := by
  classical
  simp [crossRows]

def separation {lam : YoungDiagram} (p : Cell lam × Cell lam) : ℤ :=
  YoungDiagram.cellContent p.1.val - YoungDiagram.cellContent p.2.val

def factor (Q : K) {lam : YoungDiagram} (p : Cell lam × Cell lam) : K :=
  additiveContent Q (separation p + 1) / additiveContent Q (separation p)

def weight (Q : K) (μ : YoungDiagram) {lam : YoungDiagram} (U : StandardYoungTableau lam) : K :=
  ∏ p ∈ crossRows μ lam, if U p.2 < U p.1 then factor Q p else 1

theorem upper_right {μ lam : YoungDiagram} (h : Interlaces μ lam)
    {p : Cell lam × Cell lam} (hp : CrossRow μ p) : p.2.val.2 < p.1.val.2 := by
  have hb : p.2.val.2 < lam.rowLen p.2.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp p.2.property
  have ht : μ.rowLen p.1.val.1 ≤ p.1.val.2 :=
    Nat.le_of_not_gt (fun hc => hp.1 (YoungDiagram.mem_iff_lt_rowLen.mpr hc))
  exact hb.trans_le ((lam.rowLen_anti _ _ hp.2.2).trans ((h _).1.trans ht))

theorem separation_gt_one {μ lam : YoungDiagram} (h : Interlaces μ lam)
    {p : Cell lam × Cell lam} (hp : CrossRow μ p) : 1 < separation p := by
  have hc := upper_right h hp
  have hr := hp.2.2
  change 1 < ((p.1.val.2 : ℤ) - (p.1.val.1 : ℤ)) -
    ((p.2.val.2 : ℤ) - (p.2.val.1 : ℤ))
  omega

theorem content_ne_zero {q : Kˣ} (reg : Regular q) {d : ℤ} (hd : 0 < d) :
    additiveContent ((q : K) ^ 2) d ≠ 0 := by
  have h := reg d.toNat (by omega)
  rwa [Int.toNat_of_nonneg hd.le] at h

theorem weight_ne_zero {q : Kˣ} (reg : Regular q) {μ lam : YoungDiagram}
    (h : Interlaces μ lam) (U : StandardYoungTableau lam) :
    weight ((q : K) ^ 2) μ U ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  split_ifs
  · have hd := separation_gt_one h (mem_crossRows.mp hp)
    exact div_ne_zero (content_ne_zero reg (by omega)) (content_ne_zero reg (by omega))
  · exact one_ne_zero

-- Comparisons of distinct labels are unchanged away from the two ordered
-- versions of the exchanged pair.
private theorem swap_lt_iff {m k : ℕ} (hk : k + 1 < m) {x y : Fin m}
    (hxy : x ≠ y)
    (h₁ : ¬ (x = ⟨k, by omega⟩ ∧ y = ⟨k + 1, hk⟩))
    (h₂ : ¬ (y = ⟨k, by omega⟩ ∧ x = ⟨k + 1, hk⟩)) :
    Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ x <
      Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ y ↔ x < y := by
  have hcov : (⟨k, by omega⟩ : Fin m) ⋖ ⟨k + 1, hk⟩ :=
    Fin.covBy_of_val_add_one_eq rfl
  refine ⟨fun hs => ?_, fun h => Equiv.swap_apply_lt_swap_apply hcov h h₁⟩
  by_contra hn
  exact (Equiv.swap_apply_lt_swap_apply hcov (lt_of_le_of_ne (le_of_not_gt hn) hxy.symm) h₂).not_gt hs

theorem weight_swap_upper_first (Q : K) {μ lam : YoungDiagram}
    (U : StandardYoungTableau lam) {k : ℕ} (hk : k + 1 < lam.card)
    (hs : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1)
    {p : Cell lam × Cell lam} (hp : CrossRow μ p)
    (ht : U p.1 = ⟨k, by omega⟩) (hb : U p.2 = ⟨k + 1, hk⟩) :
    weight Q μ (U.swap k hk hs) = factor Q p * weight Q μ U := by
  classical
  let V := U.swap k hk hs
  let s := crossRows μ lam
  let F (T : StandardYoungTableau lam) (z : Cell lam × Cell lam) :=
    if T z.2 < T z.1 then factor Q z else 1
  have hprod : (∏ z ∈ s.erase p, F V z) = ∏ z ∈ s.erase p, F U z := by
    apply Finset.prod_congr rfl
    intro z hz
    obtain ⟨hzne, hzmem⟩ := Finset.mem_erase.mp hz
    have hzrow := (mem_crossRows.mp hzmem).2.2
    have hzlabel : U z.2 ≠ U z.1 := by
      intro he
      have hc := congrArg (fun c : Cell lam => c.val.1) (U.injective he)
      exact hzrow.ne hc.symm
    have h₁ : ¬ (U z.2 = ⟨k, by omega⟩ ∧ U z.1 = ⟨k + 1, hk⟩) := by
      rintro ⟨h₂, h₁⟩
      have e₂ := congrArg (fun c : Cell lam => c.val.1) (U.injective (h₂.trans ht.symm))
      have e₁ := congrArg (fun c : Cell lam => c.val.1) (U.injective (h₁.trans hb.symm))
      have hprow := hp.2.2
      omega
    have h₂ : ¬ (U z.1 = ⟨k, by omega⟩ ∧ U z.2 = ⟨k + 1, hk⟩) := by
      rintro ⟨h₁, h₂⟩
      exact hzne (Prod.ext (U.injective (h₁.trans ht.symm)) (U.injective (h₂.trans hb.symm)))
    have hcmp : V z.2 < V z.1 ↔ U z.2 < U z.1 := by
      simp only [V, StandardYoungTableau.swap_apply]
      exact swap_lt_iff hk hzlabel h₁ h₂
    simp only [F, hcmp]
  have hlt : U p.1 < U p.2 := by rw [ht, hb]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  have hV : V p.2 < V p.1 := by
    simp only [V, StandardYoungTableau.swap_apply, ht, hb, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  have hmem : p ∈ s := mem_crossRows.mpr hp
  change (∏ z ∈ s, F V z) = factor Q p * (∏ z ∈ s, F U z)
  rw [← Finset.prod_erase_mul s (F V) hmem, ← Finset.prod_erase_mul s (F U) hmem, hprod]
  simp only [F, ite_eq_left hV, ite_eq_right hlt.not_gt, mul_one]
  exact mul_comm _ _

-- Use additive contents for both adjacent label orders. This also applies at Q = 1.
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

private theorem weight_swap_lower_first {q : Kˣ} (reg : Regular q) {μ lam : YoungDiagram}
    (h : Interlaces μ lam) (U : StandardYoungTableau lam) {k : ℕ} (hk : k + 1 < lam.card)
    (hs : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1)
    {p : Cell lam × Cell lam} (hp : CrossRow μ p)
    (ht : U p.1 = ⟨k + 1, hk⟩) (hb : U p.2 = ⟨k, by omega⟩) :
    weight ((q : K) ^ 2) μ (U.swap k hk hs) =
      (additiveContent ((q : K) ^ 2) (separation p) /
        additiveContent ((q : K) ^ 2) (separation p + 1)) * weight ((q : K) ^ 2) μ U := by
  let V := U.swap k hk hs
  have hV : |YoungTableau.axialDistance V.toTableau k hk| ≠ 1 := by
    simpa only [V, StandardYoungTableau.toTableau_swap, YoungTableau.axialDistance_relabel_swap,
      abs_neg] using hs
  have he := weight_swap_upper_first ((q : K) ^ 2) V hk hV hp
    (by simp [V, ht]) (by simp [V, hb])
  have hback : V.swap k hk hV = U := StandardYoungTableau.swap_swap U k hk hs hV
  rw [hback] at he
  have hd := separation_gt_one h hp
  have h0 := content_ne_zero reg (show 0 < separation p by omega)
  have h1 := content_ne_zero reg (show 0 < separation p + 1 by omega)
  change weight ((q : K) ^ 2) μ V = _
  rw [he, factor, ← mul_assoc, div_mul_div_cancel₀ h1, div_self h0, one_mul]

private theorem diag_weight_of_rows {q : Kˣ} (reg : Regular q) {μ lam : YoungDiagram}
    (h : Interlaces μ lam) (U : StandardYoungTableau lam) {k : ℕ} (hk : k + 1 < lam.card)
    (hs : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1)
    {x y : Cell lam} (hx : U x = ⟨k, by omega⟩) (hy : U y = ⟨k + 1, hk⟩)
    (hxt : x.val ∉ μ) (hyt : y.val ∉ μ) (hrow : x.val.1 ≠ y.val.1) :
    let Q := (q : K) ^ 2
    let d := YoungTableau.axialDistance U.toTableau k hk
    seminormalDiag Q d * weight Q μ U +
        seminormalOffDiag Q d * weight Q μ (U.swap k hk hs) =
      Q * weight Q μ U := by
  dsimp only
  have hdist := YoungTableau.axialDistance_eq_of_apply_eq U.toTableau
    (show U.toTableau x = ⟨k, by omega⟩ from hx)
    (show U.toTableau y = ⟨k + 1, hk⟩ from hy)
  have hQ : (q : K) ^ 2 ≠ 0 := pow_ne_zero 2 (Units.ne_zero q)
  rcases lt_or_gt_of_ne hrow with hr | hr
  · let p : Cell lam × Cell lam := (x, y)
    have hp : CrossRow μ p := ⟨hxt, hyt, hr⟩
    have hd := separation_gt_one h hp
    have hscl := (horizontal_swap_ratios _ hQ _ hd (content_ne_zero reg (by omega))
      (content_ne_zero reg (by omega))).1
    have hdist' : YoungTableau.axialDistance U.toTableau k hk = -separation p := by
      rw [hdist, separation, neg_sub]
    rw [hdist', weight_swap_upper_first _ U hk hs hp hx hy, factor, ← mul_assoc,
      ← add_mul, hscl]
  · let p : Cell lam × Cell lam := (y, x)
    have hp : CrossRow μ p := ⟨hyt, hxt, hr⟩
    have hd := separation_gt_one h hp
    have hscl := (horizontal_swap_ratios _ hQ _ hd (content_ne_zero reg (by omega))
      (content_ne_zero reg (by omega))).2
    have hdist' : YoungTableau.axialDistance U.toTableau k hk = separation p := hdist
    rw [hdist', weight_swap_lower_first reg h U hk hs hp hy hx, ← mul_assoc,
      ← add_mul, hscl]

theorem mul_diag_weight {q : Kˣ} (reg : Regular q) {μ lam : YoungDiagram}
    (h : Interlaces μ lam) (U : StandardYoungTableau lam) (hU : FitsPrefix μ U)
    {k : ℕ} (hk : k + 1 < lam.card) (ha : μ.card ≤ k) :
    let Q := (q : K) ^ 2
    let d := YoungTableau.axialDistance U.toTableau k hk
    seminormalDiag Q d * weight Q μ U +
      (if hs : |d| = 1 then 0
       else seminormalOffDiag Q d * weight Q μ (U.swap k hk hs)) =
      Q * weight Q μ U := by
  dsimp only
  obtain ⟨x, hx⟩ := U.surjective (⟨k, by omega⟩ : Fin lam.card)
  obtain ⟨y, hy⟩ := U.surjective (⟨k + 1, hk⟩ : Fin lam.card)
  have hxt : x.val ∉ μ := by
    rw [hU x, hx]
    exact Nat.not_lt_of_ge ha
  have hyt : y.val ∉ μ := by
    rw [hU y, hy]
    exact Nat.not_lt_of_ge (ha.trans (Nat.le_succ k))
  by_cases hr : x.val.1 = y.val.1
  · have hd : YoungTableau.axialDistance U.toTableau k hk = 1 := by
      apply (U.axialDistance_eq_one_iff k hk).mpr
      rw [← hx, ← hy, ← StandardYoungTableau.toTableau_apply,
        ← StandardYoungTableau.toTableau_apply, YoungTableau.rowIndex_apply,
        YoungTableau.rowIndex_apply]
      exact hr.symm
    have hs : |YoungTableau.axialDistance U.toTableau k hk| = 1 := by simp [hd]
    rw [dite_eq_left hs, hd, seminormalDiag_one, add_zero]
  · have hs : |YoungTableau.axialDistance U.toTableau k hk| ≠ 1 := by
      intro he
      rw [abs_eq zero_le_one] at he
      rcases he with he | he
      · have he := (U.axialDistance_eq_one_iff k hk).mp he
        rw [← hx, ← hy, ← StandardYoungTableau.toTableau_apply,
          ← StandardYoungTableau.toTableau_apply, YoungTableau.rowIndex_apply,
          YoungTableau.rowIndex_apply] at he
        exact hr he.symm
      · have he := (U.axialDistance_eq_neg_one_iff k hk).mp he
        rw [← hx, ← hy, ← StandardYoungTableau.toTableau_apply,
          ← StandardYoungTableau.toTableau_apply, YoungTableau.colIndex_apply,
          YoungTableau.colIndex_apply] at he
        rcases lt_or_gt_of_ne hr with hr | hr
        · exact (upper_right h (p := (x,y)) ⟨hxt, hyt, hr⟩).ne he
        · exact (upper_right h (p := (y,x)) ⟨hyt, hxt, hr⟩).ne he.symm
    rw [dite_eq_right hs]
    exact diag_weight_of_rows reg h U hk hs hx hy hxt hyt hr


end
end FullKernelHorizontalTail

end

section

namespace FullKernelProof.FixedTail

open TauCeti TauCeti.TypeAHeckeAlgebra FullKernelHorizontalTail

noncomputable section

variable {μ lam : YoungDiagram}

/-- Rank the skew cells by the ambient row-superstandard tableau. Strict
row and column order survive restricting to the skew finset and reindexing
it by its sorted labels. -/
def availableTail (hle : μ ≤ lam) {b : ℕ} (hab : μ.card + b = lam.card) : Tail μ lam b := by
  classical
  let R := StandardYoungTableau.rowSuperstandard lam
  let s : Finset (Fin lam.card) := Finset.univ.filter (fun i => (R.toTableau.symm i).val ∉ μ)
  let E : SkewCell μ lam ≃ ↥s := {
    toFun := fun c => ⟨R (outerCell c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← StandardYoungTableau.toTableau_apply, Equiv.symm_apply_apply]
      change c.val ∉ μ.cells
      exact (Finset.mem_sdiff.mp c.property).2⟩⟩
    invFun := fun i =>
      ⟨(R.toTableau.symm i.val).val, Finset.mem_sdiff.mpr
        ⟨(R.toTableau.symm i.val).property, (Finset.mem_filter.mp i.property).2⟩⟩
    left_inv := fun c => Subtype.ext (by
      simp only [← StandardYoungTableau.toTableau_apply, Equiv.symm_apply_apply]
      rfl)
    right_inv := fun i => Subtype.ext (by
      change R.toTableau (R.toTableau.symm i.val) = i.val
      rw [Equiv.apply_symm_apply]) }
  have hs : s.card = b := by
    have hcount : (lam.cells \ μ.cells).card = s.card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr E
    have hdiff : (lam.cells \ μ.cells).card + μ.card = lam.card :=
      Finset.card_sdiff_add_card_eq_card (show μ.cells ⊆ lam.cells from hle)
    omega
  let F := (s.orderIsoOfFin hs).symm
  exact {
    label := E.trans F.toEquiv
    row_lt := fun ⟨⟨i, j⟩, hc⟩ ⟨⟨i', j'⟩, hd⟩ heq hlt => by
      change i = i' at heq
      subst i'
      apply F.strictMono
      exact R.row_strict hlt (Finset.mem_sdiff.mp hd).1
    col_lt := fun ⟨⟨i, j⟩, hc⟩ ⟨⟨i', j'⟩, hd⟩ hlt heq => by
      change j = j' at heq
      subst j'
      apply F.strictMono
      exact R.col_strict hlt (Finset.mem_sdiff.mp hd).1 }

/-- Interpret the ambient product on the actual fixed-tail carrier. -/
def tailWeight {K : Type} [Field K] (Q : K) (hle : μ ≤ lam) {b : ℕ}
    (hab : μ.card + b = lam.card) (S : Tail μ lam b) : K :=
  weight Q μ (glue hle hab (StandardYoungTableau.rowSuperstandard μ) S)

theorem tailWeight_nonzero {K : Type} [Field K] {q : Kˣ} (reg : Regular q)
    (h : Interlaces μ lam) (hle : μ ≤ lam) {b : ℕ} (hab : μ.card + b = lam.card)
    (S : Tail μ lam b) : tailWeight ((q : K) ^ 2) hle hab S ≠ 0 :=
  weight_ne_zero reg h _

theorem tailWeight_equation {K : Type} [Field K] {q : Kˣ} (reg : Regular q)
    (h : Interlaces μ lam) (hle : μ ≤ lam) {b : ℕ} (hab : μ.card + b = lam.card)
    (S : Tail μ lam b) {j : ℕ} (hj : j + 1 < b) :
    let Q := (q : K) ^ 2
    let d := tailDistance S j hj
    let w := tailWeight Q hle hab
    let P := StandardYoungTableau.rowSuperstandard μ
    seminormalDiag Q d * w S +
      (if hn : |d| = 1 then 0 else seminormalOffDiag Q d * w (tailSwap hle hab P S hj hn)) =
      Q * w S := by
  dsimp only
  let P := StandardYoungTableau.rowSuperstandard μ
  let U := glue hle hab P S
  have hdist := glue_tail_distance hle hab P S hj
  have hcalc := mul_diag_weight reg h U (glue_hasShape hle hab P S)
    (k := μ.card + j) (by omega) (Nat.le_add_right ..)
  dsimp only at hcalc
  split_ifs with hn
  · have hU : |YoungTableau.axialDistance U.toTableau (μ.card + j) (by omega)| = 1 :=
      (congrArg abs hdist).trans hn
    rw [dite_eq_left hU, hdist] at hcalc
    exact hcalc
  · have hU : |YoungTableau.axialDistance U.toTableau (μ.card + j) (by omega)| ≠ 1 :=
      fun hm => hn ((congrArg abs hdist).symm.trans hm)
    rw [dite_eq_right hU, hdist, glue_tail_swap hle hab P P S hj hn] at hcalc
    exact hcalc

private theorem le_of_interlaces (h : Interlaces μ lam) : μ ≤ lam :=
  fun _ hc => YoungDiagram.mem_iff_lt_rowLen.mpr
    ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (h _).2)

theorem horizontalTailIntertwiner {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    (a b : ℕ) (μ lam : YoungDiagram) (ha : a = μ.card) (hab : a + b = lam.card)
    (h : Interlaces μ lam) :
    let H := TypeAHeckeAlgebra K q
    let source := (seminormalRep q μ (fun d hd _ => reg d hd)).comp
      (AlgEquiv.cast (R := K) (A := H) ha).toAlgHom
    let ambient := (seminormalRep q lam (fun d hd _ => reg d hd)).comp
      (AlgEquiv.cast (R := K) (A := H) hab).toAlgHom
    ∃ L : (StandardYoungTableau μ → K) →ₗ[K] (StandardYoungTableau lam → K),
      Function.Injective L ∧
      (∀ x : H a, ambient (castAdd K q a b x) ∘ₗ L = L ∘ₗ source x) ∧
      (∀ j : Fin (b - 1), ambient (natAdd K q a b (T q j)) ∘ₗ L = (q : K) • L) := by
  subst a
  let hle := le_of_interlaces h
  let S := availableTail hle hab
  let w := tailWeight ((q : K) ^ 2) hle hab
  refine ⟨weighted hle hab w, weighted_injective hle hab w S
    (tailWeight_nonzero reg h hle hab S), ?_, ?_⟩
  · intro x
    exact weighted_prefix hle hab q reg w x
  · intro j
    have hj : j.val + 1 < b := by have := j.isLt; omega
    exact weighted_tail_generator hle hab q reg w
      (StandardYoungTableau.rowSuperstandard μ) j hj
      (fun S => tailWeight_equation reg h hle hab S hj)


end

end FullKernelProof.FixedTail

end

section

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum

open FullKernelProof (horizontalStripIntertwinerTarget diagramAction normalizedBlocks
  propagate_nonzero_on_horizontal_edge)

theorem checkedHorizontalStripIntertwiner : horizontalStripIntertwinerTarget := by
  intro K _ q reg a b μ lam ha hab h
  exact FixedTail.horizontalTailIntertwiner q reg a b μ lam ha hab h


end FullKernelProof

end

section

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

theorem placeBlock_assoc {a b c d m t : ℕ}
    (hab : a + b = m) (hmc : m + c = t) (hbc : b + c = d) (had : a + d = t)
    (x : H a) (y : H b) (z : H c) :
    placeBlock q hmc (placeBlock q hab x y) z =
      placeBlock q had x (placeBlock q hbc y z) := by
  apply toInfinite_injective K q t
  simp only [toInfinite_placeBlock, map_mul, InfiniteTypeAHeckeAlgebra.shift_shift,
    hab, mul_assoc]

end FinitePlacement

end FullKernelTower

end

section

namespace FullKernelTower

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum
open scoped BigOperators

open FullKernelProof (diagramAction weightedBlocks row_prefix_of_projector_nonzero
  blockNormalizer normalizedBlocks propagate_nonzero_on_horizontal_edge
  horizontalStripIntertwinerTarget)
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

end

section

open private complexRegularity ratFuncRegularity corner_kernel_iff from FusedCentrality.MinimalKernelGeneration

theorem BaseConnectionAudit : (
let cornerAction :=
  fun (K H U : Type) [Field K] [Ring H] [Algebra K H] [AddCommGroup U] [Module K U]
      (π : H →ₐ[K] Module.End K U) (e : H) (he : IsIdempotentElem e) =>
    let A := IsIdempotentElem.Corner he
    let V := LinearMap.range (π e)
    show A →+* Module.End K ↥V from by
      let preserves (x : A) : ∀ v ∈ V, π (Subtype.val x) v ∈ V := by
        intro v _
        have hx := ((Subsemigroup.mem_corner_iff he).mp (Subtype.property x)).1
        refine ⟨π (Subtype.val x) v, ?_⟩
        change π e (π (Subtype.val x) v) = _
        rw [← mul_apply_eq_comp, ← map_mul, hx]
      let act (x : A) : Module.End K ↥V :=
        LinearMap.restrict (π (Subtype.val x)) (preserves x)
      refine { toFun := act, map_zero' := ?zero, map_one' := ?one,
               map_add' := ?add, map_mul' := ?mul }
      case zero =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π 0 (Subtype.val v) = 0
        simp only [map_zero, LinearMap.zero_apply]
      case one =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π e (Subtype.val v) = Subtype.val v
        obtain ⟨w, hw⟩ := (LinearMap.mem_range.mp (Subtype.property v))
        rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
      case add =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x + Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (Subtype.val v) + π (Subtype.val y) (Subtype.val v)
        simp only [map_add, LinearMap.add_apply]
      case mul =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x * Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (π (Subtype.val y) (Subtype.val v))
        rw [map_mul, mul_apply_eq_comp]
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (hN : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
      let cs := TauCeti.permCoxeterSystem m
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun n => ((q : K) ^ 2) ^ n)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      let hQP : IsUnit QP := by
        apply isUnit_iff_ne_zero.mpr
        dsimp only [QP]
        refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
        simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
          regular (j + 1) (Nat.succ_pos j)
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H m := (↑((IsUnit.unit hQP)⁻¹) : K) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
            TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
      let prefixIndices : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units (H m) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let he : IsIdempotentElem e := by
        obtain ⟨he, _⟩ :=
          (ParabolicSymmetrizer K q N (Nat.le_trans hN (Nat.le_succ N)) k hk hQP).2.2
        exact he
      let A := IsIdempotentElem.Corner he
      let middle : H m := (↑Gamma : H m) * a * (↑(Gamma⁻¹) : H m)
      let X : A := ⟨e * middle * e, ⟨middle, rfl⟩⟩
      let U := PiTensorProduct K (fun _ : Fin m => Finsupp (Fin N) K)
      let tensorBasis : U ≃ₗ[K] Finsupp (Fin m → Fin N) K := by
        classical
        exact PiTensorProduct.ofFinsuppEquiv'
      let colourRev : Equiv.Perm (Fin m → Fin N) :=
        Equiv.piCongrRight (fun _ : Fin m => (Fin.revPerm : Equiv.Perm (Fin N)))
      let reverseWords : Finsupp (Fin m → Fin N) K ≃ₗ[K] Finsupp (Fin m → Fin N) K :=
        Finsupp.domLCongr colourRev
      let wordToTensor := LinearEquiv.trans reverseWords (LinearEquiv.symm tensorBasis)
      let π : H m →ₐ[K] Module.End K U :=
        AlgHom.comp (AlgEquiv.toAlgHom (LinearEquiv.conjAlgEquiv K wordToTensor))
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q (n := m))
      let _ρ := cornerAction K (H m) U π e he
      TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q X.val = 0 ∧
      ∀ lam : Nat.Partition m, N < (YoungDiagram.ofPartition lam).colLen 0 →
        MinimalSpectrum.split q regular m e lam ≠ 0 →
        MinimalSpectrum.split q regular m X.val lam ≠ 0
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
) :=
by
  classical
  intro cornerAction endpoint
  constructor
  · intro q hq N hN r k hk m H cs qInteger QP hQP coordinates P e prefixIndices a b
      word Gamma he A middle X U tensorBasis colourRev reverseWords wordToTensor π ρ
    let reg := complexRegularity q hq
    have hbase := MinimalKernelGeneration.1 q hq N hN k hk
    change TwoSidedIdeal.span ({X} : Set A) = TwoSidedIdeal.ker ρ at hbase
    have hX : X ∈ TwoSidedIdeal.ker ρ := by
      rw [← hbase]
      exact TwoSidedIdeal.subset_span (Set.mem_singleton X)
    exact ⟨(corner_kernel_iff (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q)
      wordToTensor e he ρ (fun _ _ => rfl) X).mp hX,
      fun lam hN he0 => FullKernelProof.support_of_base_kernel q reg wordToTensor e he
        ρ (fun _ _ => rfl) X hbase lam hN he0⟩
  · intro N hN r k hk m H cs qInteger QP hQP coordinates P e prefixIndices a b
      word Gamma he A middle X U tensorBasis colourRev reverseWords wordToTensor π ρ
    let q := Units.mk0 (RatFunc.X : RatFunc Complex) RatFunc.X_ne_zero
    let reg := ratFuncRegularity
    have hbase := MinimalKernelGeneration.2 N hN k hk
    change TwoSidedIdeal.span ({X} : Set A) = TwoSidedIdeal.ker ρ at hbase
    have hX : X ∈ TwoSidedIdeal.ker ρ := by
      rw [← hbase]
      exact TwoSidedIdeal.subset_span (Set.mem_singleton X)
    exact ⟨(corner_kernel_iff (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q)
      wordToTensor e he ρ (fun _ _ => rfl) X).mp hX,
      fun lam hN he0 => FullKernelProof.support_of_base_kernel q reg wordToTensor e he
        ρ (fun _ _ => rfl) X hbase lam hN he0⟩

end

section

open private complexRegularity ratFuncRegularity from FusedCentrality.MinimalKernelGeneration

-- Check the connection to both branches of the reviewed type, isolating
-- the tower obligations for subsequent proof work.
theorem AssemblyAudit : (
let cornerAlgebra := fun (K H : Type) [Field K] [Ring H] [Algebra K H]
    (e : H) (he : IsIdempotentElem e) =>
  let A := IsIdempotentElem.Corner he
  show Algebra K A from by
    let scalar (c : K) : A := ⟨c • e, (Subsemigroup.mem_corner_iff he).2
      ⟨by rw [mul_smul_comm, he.eq], by rw [smul_mul_assoc, he.eq]⟩⟩
    let scalars : K →+* A :=
      { toFun := scalar
        map_zero' := Subtype.ext (zero_smul K e)
        map_one' := Subtype.ext (one_smul K e)
        map_add' := fun c d => Subtype.ext (add_smul c d e)
        map_mul' := fun c d => Subtype.ext (show (c * d) • e = (c • e) * (d • e) from by
          rw [smul_mul_assoc, mul_smul_comm, he.eq, smul_smul]) }
    exact RingHom.toAlgebra' scalars (fun c x => Subtype.ext (by
      change (c • e) * Subtype.val x = Subtype.val x * (c • e)
      obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).1 (Subtype.property x)
      rw [smul_mul_assoc, mul_smul_comm, hl, hr]))
let cornerAction :=
  fun (K H U : Type) [Field K] [Ring H] [Algebra K H] [AddCommGroup U] [Module K U]
      (π : H →ₐ[K] Module.End K U) (e : H) (he : IsIdempotentElem e) =>
    let A := IsIdempotentElem.Corner he
    letI : Algebra K A := cornerAlgebra K H e he
    let V := LinearMap.range (π e)
    show A →ₐ[K] Module.End K ↥V from by
      let preserves (x : A) : ∀ v ∈ V, π (Subtype.val x) v ∈ V := by
        intro v _
        have hx := ((Subsemigroup.mem_corner_iff he).1 (Subtype.property x)).1
        refine ⟨π (Subtype.val x) v, ?_⟩
        change π e (π (Subtype.val x) v) = _
        rw [← mul_apply_eq_comp, ← map_mul, hx]
      let act (x : A) : Module.End K ↥V :=
        LinearMap.restrict (π (Subtype.val x)) (preserves x)
      have fixed (v : ↥V) : π e (Subtype.val v) = Subtype.val v := by
        obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Subtype.property v)
        rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
      refine { toFun := act, map_zero' := ?zero, map_one' := ?one,
               map_add' := ?add, map_mul' := ?mul, commutes' := ?scalar }
      case zero =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π 0 (Subtype.val v) = 0
        simp only [map_zero, LinearMap.zero_apply]
      case one =>
        apply LinearMap.ext
        intro v
        exact Subtype.ext (fixed v)
      case add =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x + Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (Subtype.val v) + π (Subtype.val y) (Subtype.val v)
        simp only [map_add, LinearMap.add_apply]
      case mul =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x * Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (π (Subtype.val y) (Subtype.val v))
        rw [map_mul, mul_apply_eq_comp]
      case scalar =>
        intro c
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (c • e) (Subtype.val v) = c • Subtype.val v
        rw [_root_.map_smul, LinearMap.smul_apply, fixed]
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  let H := fun m : Nat => TauCeti.TypeAHeckeAlgebra K q m
  let m := fun {s : Nat} (k : Fin s → Nat) => Finset.sum Finset.univ k
  let qInteger := fun j : Nat =>
    Finset.sum (Finset.range j) (fun a => ((q : K) ^ 2) ^ a)
  let QP := fun {s : Nat} (k : Fin s → Nat) =>
    Finset.prod Finset.univ (fun i : Fin s =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
  let quantumUnit (s : Nat) (k : Fin s → Nat) : IsUnit (QP k) := by
    apply isUnit_iff_ne_zero.mpr
    dsimp only [QP]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
    simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
      regular (j + 1) (Nat.succ_pos j)
  let e := fun {s : Nat} (k : Fin s → Nat) =>
    let cs := TauCeti.permCoxeterSystem (m k)
    let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
    let P := TauCeti.fiberSubgroup (fun x : Fin (m k) => (coordinates x).1)
    letI : Fintype ↥P := Fintype.ofFinite ↥P
    (↑((IsUnit.unit (quantumUnit s k))⁻¹) : K) •
      Finset.sum Finset.univ (fun p : ↥P =>
        (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
          TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
  let idempotent (s : Nat) (hs : 2 ≤ s) (k : Fin s → Nat) (hk : ∀ i : Fin s, 0 < k i) :
      IsIdempotentElem (e k) := by
    cases s with
    | zero => exact (Nat.not_succ_le_zero 1 hs).elim
    | succ u =>
      obtain ⟨he, _⟩ := (_root_.ParabolicSymmetrizer K q u hs k hk (quantumUnit (u + 1) k)).2.2
      exact he
  let blockInclusion := fun (a b : Nat) (x : H a) (y : H b) =>
    (TauCeti.TypeAHeckeAlgebra.stageEquiv K q (a + b)).symm
      (TauCeti.InfiniteTypeAHeckeAlgebra.blockIncl K q a b
        (TensorProduct.tmul K
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q a x)
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q b y)))
  ∀ (N : Nat) (hN : 2 ≤ N),
    let r := N + 1
    ∀ (n : Nat) (hn : N < n) (k : Fin n → Nat) (hk : ∀ i : Fin n, 0 < k i),
      Antitone k →
      let d := n - r
      let split : r + d = n := Nat.add_sub_of_le hn
      let blocks := fun i : Fin (r + d) => k (Fin.cast split i)
      let initialBlocks := fun i : Fin r => blocks (Fin.castAdd d i)
      let suffix := fun i : Fin d => blocks (Fin.natAdd r i)
      let strandSplit : m initialBlocks + m suffix = m k := by
        have hcount := Fin.sum_univ_add blocks
        have hcast := Fintype.sum_equiv (Fin.castOrderIso split).toEquiv blocks k (fun _ => rfl)
        exact Eq.trans hcount.symm hcast
      let cs := TauCeti.permCoxeterSystem (m initialBlocks)
      let prefixIndices : Set (Fin (m initialBlocks - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H (m initialBlocks) := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) initialBlocks
      let word : List (Fin (m initialBlocks - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m initialBlocks - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m initialBlocks - 1)))) (List.finRange r)
      let Gamma : Units (H (m initialBlocks)) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H (m initialBlocks) :=
        e initialBlocks * (↑Gamma : H (m initialBlocks)) * a * (↑(Gamma⁻¹) : H (m initialBlocks)) * e initialBlocks
      let included : H (m k) := AlgEquiv.cast (R := K) (A := H) strandSplit
        (blockInclusion (m initialBlocks) (m suffix) X (e suffix))
      let he := idempotent n (Nat.le_trans hN (Nat.le_of_lt hn)) k hk
      let A := IsIdempotentElem.Corner he
      letI : Algebra K A := cornerAlgebra K (H (m k)) (e k) he
      let U := PiTensorProduct K (fun _ : Fin (m k) => Finsupp (Fin N) K)
      let tensorBasis : U ≃ₗ[K] Finsupp (Fin (m k) → Fin N) K := by
        classical
        exact PiTensorProduct.ofFinsuppEquiv'
      let colourRev : Equiv.Perm (Fin (m k) → Fin N) :=
        Equiv.piCongrRight (fun _ : Fin (m k) => (Fin.revPerm : Equiv.Perm (Fin N)))
      let reverseWords : Finsupp (Fin (m k) → Fin N) K ≃ₗ[K] Finsupp (Fin (m k) → Fin N) K :=
        Finsupp.domLCongr colourRev
      let wordToTensor := LinearEquiv.trans reverseWords (LinearEquiv.symm tensorBasis)
      let π : H (m k) →ₐ[K] Module.End K U :=
        AlgHom.comp (AlgEquiv.toAlgHom (LinearEquiv.conjAlgEquiv K wordToTensor))
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q (n := m k))
      let ρ := cornerAction K (H (m k)) U π (e k) he
      (∃ Xn : A, Subtype.val Xn = included ∧
        (∀ lam : Nat.Partition (m k), (YoungDiagram.ofPartition lam).colLen 0 ≤ N →
          MinimalSpectrum.split q regular (m k) Xn.val lam = 0) ∧
        (∀ lam : Nat.Partition (m k), N < (YoungDiagram.ofPartition lam).colLen 0 →
          MinimalSpectrum.split q regular (m k) (e k) lam ≠ 0 →
          MinimalSpectrum.split q regular (m k) Xn.val lam ≠ 0)) →
      ∃ Xn : A,
        Subtype.val Xn = included ∧
        let J := TwoSidedIdeal.span ({Xn} : Set A)
        TwoSidedIdeal.ker ρ = J ∧
        ∃ f : (TwoSidedIdeal.ringCon J).Quotient ≃ₐ[K] AlgHom.range ρ,
          ∀ x : A, Subtype.val (f (RingCon.mkₐ K (TwoSidedIdeal.ringCon J) x)) = ρ x
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
) :=
by
  classical
  intro cornerAlgebra cornerAction endpoint
  constructor
  · intro q hq
    let reg := complexRegularity q hq
    intro N hN r n hn k hk hsort d split blocks initialBlocks suffix strandSplit cs prefixIndices a b
      word Gamma X included he A U tensorBasis colourRev reverseWords wordToTensor π ρ hdata
    obtain ⟨Xn, hval, hallowed, hforbidden⟩ := hdata
    refine ⟨Xn, hval, ?_⟩
    exact FullKernelProof.finish_with_block_support q reg wordToTensor _ he ρ
      (fun _ _ => rfl) Xn hallowed hforbidden
  · let q := Units.mk0 (RatFunc.X : RatFunc Complex) RatFunc.X_ne_zero
    let reg := ratFuncRegularity
    intro N hN r n hn k hk hsort d split blocks initialBlocks suffix strandSplit cs prefixIndices a b
      word Gamma X included he A U tensorBasis colourRev reverseWords wordToTensor π ρ hdata
    obtain ⟨Xn, hval, hallowed, hforbidden⟩ := hdata
    refine ⟨Xn, hval, ?_⟩
    exact FullKernelProof.finish_with_block_support q reg wordToTensor _ he ρ
      (fun _ _ => rfl) Xn hallowed hforbidden

end

section

namespace FullKernelTower

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum
open scoped BigOperators

open FullKernelProof (diagramAction weightedBlocks blockNormalizer normalizedBlocks
  horizontalStripIntertwinerTarget normalizedBlocks_idempotent placed_corner_membership
  placed_jimbo_kernel_product_zero)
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

end

section

namespace FullKernelTower

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum

open FullKernelProof (horizontalStripIntertwinerTarget normalizedBlocks stage_block_eq)
open private complexRegularity ratFuncRegularity from FusedCentrality.MinimalKernelGeneration


private theorem transport_data {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    {m N : ℕ} {e e' y y' : H q m}
    (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (hE : e' = e) (hY : y' = y)
    (h : ∃ Xn : he.Corner, Xn.val = y ∧
      (∀ l : Nat.Partition m, (YoungDiagram.ofPartition l).colLen 0 ≤ N →
        split q reg m Xn.val l = 0) ∧
      (∀ l : Nat.Partition m, N < (YoungDiagram.ofPartition l).colLen 0 →
        split q reg m e l ≠ 0 → split q reg m Xn.val l ≠ 0)) :
    ∃ Xn : he'.Corner, Xn.val = y' ∧
      (∀ l : Nat.Partition m, (YoungDiagram.ofPartition l).colLen 0 ≤ N →
        split q reg m Xn.val l = 0) ∧
      (∀ l : Nat.Partition m, N < (YoungDiagram.ofPartition l).colLen 0 →
        split q reg m e' l ≠ 0 → split q reg m Xn.val l ≠ 0) := by
  subst e'
  subst y'
  exact h

open FullKernelProof (normalizedBlocks_idempotent)

theorem reviewed_assembly
    (hprojector : ∀ {K : Type} [Field K] (q : Kˣ), Regular q → ProjectorsSplit q)
    (horiz : horizontalStripIntertwinerTarget) : (
let cornerAlgebra := fun (K H : Type) [Field K] [Ring H] [Algebra K H]
    (e : H) (he : IsIdempotentElem e) =>
  let A := IsIdempotentElem.Corner he
  show Algebra K A from by
    let scalar (c : K) : A := ⟨c • e, (Subsemigroup.mem_corner_iff he).2
      ⟨by rw [mul_smul_comm, he.eq], by rw [smul_mul_assoc, he.eq]⟩⟩
    let scalars : K →+* A :=
      { toFun := scalar
        map_zero' := Subtype.ext (zero_smul K e)
        map_one' := Subtype.ext (one_smul K e)
        map_add' := fun c d => Subtype.ext (add_smul c d e)
        map_mul' := fun c d => Subtype.ext (show (c * d) • e = (c • e) * (d • e) from by
          rw [smul_mul_assoc, mul_smul_comm, he.eq, smul_smul]) }
    exact RingHom.toAlgebra' scalars (fun c x => Subtype.ext (by
      change (c • e) * Subtype.val x = Subtype.val x * (c • e)
      obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).1 (Subtype.property x)
      rw [smul_mul_assoc, mul_smul_comm, hl, hr]))
let cornerAction :=
  fun (K H U : Type) [Field K] [Ring H] [Algebra K H] [AddCommGroup U] [Module K U]
      (π : H →ₐ[K] Module.End K U) (e : H) (he : IsIdempotentElem e) =>
    let A := IsIdempotentElem.Corner he
    letI : Algebra K A := cornerAlgebra K H e he
    let V := LinearMap.range (π e)
    show A →ₐ[K] Module.End K ↥V from by
      let preserves (x : A) : ∀ v ∈ V, π (Subtype.val x) v ∈ V := by
        intro v _
        have hx := ((Subsemigroup.mem_corner_iff he).1 (Subtype.property x)).1
        refine ⟨π (Subtype.val x) v, ?_⟩
        change π e (π (Subtype.val x) v) = _
        rw [← mul_apply_eq_comp, ← map_mul, hx]
      let act (x : A) : Module.End K ↥V :=
        LinearMap.restrict (π (Subtype.val x)) (preserves x)
      have fixed (v : ↥V) : π e (Subtype.val v) = Subtype.val v := by
        obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Subtype.property v)
        rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
      refine { toFun := act, map_zero' := ?zero, map_one' := ?one,
               map_add' := ?add, map_mul' := ?mul, commutes' := ?scalar }
      case zero =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π 0 (Subtype.val v) = 0
        simp only [map_zero, LinearMap.zero_apply]
      case one =>
        apply LinearMap.ext
        intro v
        exact Subtype.ext (fixed v)
      case add =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x + Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (Subtype.val v) + π (Subtype.val y) (Subtype.val v)
        simp only [map_add, LinearMap.add_apply]
      case mul =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x * Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (π (Subtype.val y) (Subtype.val v))
        rw [map_mul, mul_apply_eq_comp]
      case scalar =>
        intro c
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (c • e) (Subtype.val v) = c • Subtype.val v
        rw [_root_.map_smul, LinearMap.smul_apply, fixed]
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  let H := fun m : Nat => TauCeti.TypeAHeckeAlgebra K q m
  let m := fun {s : Nat} (k : Fin s → Nat) => Finset.sum Finset.univ k
  let qInteger := fun j : Nat =>
    Finset.sum (Finset.range j) (fun a => ((q : K) ^ 2) ^ a)
  let QP := fun {s : Nat} (k : Fin s → Nat) =>
    Finset.prod Finset.univ (fun i : Fin s =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
  let quantumUnit (s : Nat) (k : Fin s → Nat) : IsUnit (QP k) := by
    apply isUnit_iff_ne_zero.mpr
    dsimp only [QP]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
    simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
      regular (j + 1) (Nat.succ_pos j)
  let e := fun {s : Nat} (k : Fin s → Nat) =>
    let cs := TauCeti.permCoxeterSystem (m k)
    let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
    let P := TauCeti.fiberSubgroup (fun x : Fin (m k) => (coordinates x).1)
    letI : Fintype ↥P := Fintype.ofFinite ↥P
    (↑((IsUnit.unit (quantumUnit s k))⁻¹) : K) •
      Finset.sum Finset.univ (fun p : ↥P =>
        (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
          TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
  let idempotent (s : Nat) (hs : 2 ≤ s) (k : Fin s → Nat) (hk : ∀ i : Fin s, 0 < k i) :
      IsIdempotentElem (e k) := by
    cases s with
    | zero => exact (Nat.not_succ_le_zero 1 hs).elim
    | succ u =>
      obtain ⟨he, _⟩ := (_root_.ParabolicSymmetrizer K q u hs k hk (quantumUnit (u + 1) k)).2.2
      exact he
  let blockInclusion := fun (a b : Nat) (x : H a) (y : H b) =>
    (TauCeti.TypeAHeckeAlgebra.stageEquiv K q (a + b)).symm
      (TauCeti.InfiniteTypeAHeckeAlgebra.blockIncl K q a b
        (TensorProduct.tmul K
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q a x)
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q b y)))
  ∀ (N : Nat) (hN : 2 ≤ N),
    let r := N + 1
    ∀ (n : Nat) (hn : N < n) (k : Fin n → Nat) (hk : ∀ i : Fin n, 0 < k i),
      Antitone k →
      let d := n - r
      let split : r + d = n := Nat.add_sub_of_le hn
      let blocks := fun i : Fin (r + d) => k (Fin.cast split i)
      let initialBlocks := fun i : Fin r => blocks (Fin.castAdd d i)
      let suffix := fun i : Fin d => blocks (Fin.natAdd r i)
      let strandSplit : m initialBlocks + m suffix = m k := by
        have hcount := Fin.sum_univ_add blocks
        have hcast := Fintype.sum_equiv (Fin.castOrderIso split).toEquiv blocks k (fun _ => rfl)
        exact Eq.trans hcount.symm hcast
      let cs := TauCeti.permCoxeterSystem (m initialBlocks)
      let prefixIndices : Set (Fin (m initialBlocks - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H (m initialBlocks) := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) initialBlocks
      let word : List (Fin (m initialBlocks - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m initialBlocks - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m initialBlocks - 1)))) (List.finRange r)
      let Gamma : Units (H (m initialBlocks)) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H (m initialBlocks) :=
        e initialBlocks * (↑Gamma : H (m initialBlocks)) * a * (↑(Gamma⁻¹) : H (m initialBlocks)) * e initialBlocks
      let included : H (m k) := AlgEquiv.cast (R := K) (A := H) strandSplit
        (blockInclusion (m initialBlocks) (m suffix) X (e suffix))
      let he := idempotent n (Nat.le_trans hN (Nat.le_of_lt hn)) k hk
      let A := IsIdempotentElem.Corner he
      letI : Algebra K A := cornerAlgebra K (H (m k)) (e k) he
      let U := PiTensorProduct K (fun _ : Fin (m k) => Finsupp (Fin N) K)
      let tensorBasis : U ≃ₗ[K] Finsupp (Fin (m k) → Fin N) K := by
        classical
        exact PiTensorProduct.ofFinsuppEquiv'
      let colourRev : Equiv.Perm (Fin (m k) → Fin N) :=
        Equiv.piCongrRight (fun _ : Fin (m k) => (Fin.revPerm : Equiv.Perm (Fin N)))
      let reverseWords : Finsupp (Fin (m k) → Fin N) K ≃ₗ[K] Finsupp (Fin (m k) → Fin N) K :=
        Finsupp.domLCongr colourRev
      let wordToTensor := LinearEquiv.trans reverseWords (LinearEquiv.symm tensorBasis)
      let π : H (m k) →ₐ[K] Module.End K U :=
        AlgHom.comp (AlgEquiv.toAlgHom (LinearEquiv.conjAlgEquiv K wordToTensor))
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q (n := m k))
      let ρ := cornerAction K (H (m k)) U π (e k) he
      ∃ Xn : A,
        Subtype.val Xn = included ∧
        let J := TwoSidedIdeal.span ({Xn} : Set A)
        TwoSidedIdeal.ker ρ = J ∧
        ∃ f : (TwoSidedIdeal.ringCon J).Quotient ≃ₐ[K] AlgHom.range ρ,
          ∀ x : A, Subtype.val (f (RingCon.mkₐ K (TwoSidedIdeal.ringCon J) x)) = ρ x
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
) := by
  intro cornerAlgebra cornerAction endpoint
  constructor
  · intro q hq N hN r n hn k hk hsort
    let reg := complexRegularity q hq
    have hb := complex_exact_base q hq hN (takeBlocks k hn) (take_pos k hk hn)
    have hd := block_support_data q reg (hprojector q reg) horiz hN hn k hsort hk hb.1 hb.2
      (normalizedBlocks_idempotent q reg k)
    refine AssemblyAudit.1 q hq N hN n hn k hk hsort ?_
    refine transport_data q reg _ _ ?_ ?_ hd
    · simp only [Units.val_inv_eq_inv_val, IsUnit.unit_spec]
    · simp only [Units.val_inv_eq_inv_val, IsUnit.unit_spec, stage_block_eq, fullBaseGenerator, fullBaseWord, placeBlock]; rfl
  · intro N hN r n hn k hk hsort
    let q := Units.mk0 (RatFunc.X : RatFunc Complex) RatFunc.X_ne_zero
    let reg := ratFuncRegularity
    have hb := ratFunc_exact_base hN (takeBlocks k hn) (take_pos k hk hn)
    have hd := block_support_data q reg (hprojector q reg) horiz hN hn k hsort hk hb.1 hb.2
      (normalizedBlocks_idempotent q reg k)
    refine AssemblyAudit.2 N hN n hn k hk hsort ?_
    refine transport_data q reg _ _ ?_ ?_ hd
    · simp only [Units.val_inv_eq_inv_val, IsUnit.unit_spec]; rfl
    · simp only [Units.val_inv_eq_inv_val, IsUnit.unit_spec, stage_block_eq, fullBaseGenerator, fullBaseWord, placeBlock]; rfl


end FullKernelTower

end

section

namespace FullKernelTower
open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum

private theorem concrete_split {K : Type} [Field K] (q : Kˣ) (_ : Regular q) :
    ProjectorsSplit q := by
  intro n k s hs
  exact (FullKernelProjector.projector_split q (Nat.add_sub_of_le hs) k (strands_split k hs)).symm


end FullKernelTower

end

theorem FullKernelGeneration : (
let cornerAlgebra := fun (K H : Type) [Field K] [Ring H] [Algebra K H]
    (e : H) (he : IsIdempotentElem e) =>
  let A := IsIdempotentElem.Corner he
  show Algebra K A from by
    let scalar (c : K) : A := ⟨c • e, (Subsemigroup.mem_corner_iff he).2
      ⟨by rw [mul_smul_comm, he.eq], by rw [smul_mul_assoc, he.eq]⟩⟩
    let scalars : K →+* A :=
      { toFun := scalar
        map_zero' := Subtype.ext (zero_smul K e)
        map_one' := Subtype.ext (one_smul K e)
        map_add' := fun c d => Subtype.ext (add_smul c d e)
        map_mul' := fun c d => Subtype.ext (show (c * d) • e = (c • e) * (d • e) from by
          rw [smul_mul_assoc, mul_smul_comm, he.eq, smul_smul]) }
    exact RingHom.toAlgebra' scalars (fun c x => Subtype.ext (by
      change (c • e) * Subtype.val x = Subtype.val x * (c • e)
      obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).1 (Subtype.property x)
      rw [smul_mul_assoc, mul_smul_comm, hl, hr]))
let cornerAction :=
  fun (K H U : Type) [Field K] [Ring H] [Algebra K H] [AddCommGroup U] [Module K U]
      (π : H →ₐ[K] Module.End K U) (e : H) (he : IsIdempotentElem e) =>
    let A := IsIdempotentElem.Corner he
    letI : Algebra K A := cornerAlgebra K H e he
    let V := LinearMap.range (π e)
    show A →ₐ[K] Module.End K ↥V from by
      let preserves (x : A) : ∀ v ∈ V, π (Subtype.val x) v ∈ V := by
        intro v _
        have hx := ((Subsemigroup.mem_corner_iff he).1 (Subtype.property x)).1
        refine ⟨π (Subtype.val x) v, ?_⟩
        change π e (π (Subtype.val x) v) = _
        rw [← mul_apply_eq_comp, ← map_mul, hx]
      let act (x : A) : Module.End K ↥V :=
        LinearMap.restrict (π (Subtype.val x)) (preserves x)
      have fixed (v : ↥V) : π e (Subtype.val v) = Subtype.val v := by
        obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Subtype.property v)
        rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
      refine { toFun := act, map_zero' := ?zero, map_one' := ?one,
               map_add' := ?add, map_mul' := ?mul, commutes' := ?scalar }
      case zero =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π 0 (Subtype.val v) = 0
        simp only [map_zero, LinearMap.zero_apply]
      case one =>
        apply LinearMap.ext
        intro v
        exact Subtype.ext (fixed v)
      case add =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x + Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (Subtype.val v) + π (Subtype.val y) (Subtype.val v)
        simp only [map_add, LinearMap.add_apply]
      case mul =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x * Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (π (Subtype.val y) (Subtype.val v))
        rw [map_mul, mul_apply_eq_comp]
      case scalar =>
        intro c
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (c • e) (Subtype.val v) = c • Subtype.val v
        rw [_root_.map_smul, LinearMap.smul_apply, fixed]
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  let H := fun m : Nat => TauCeti.TypeAHeckeAlgebra K q m
  let m := fun {s : Nat} (k : Fin s → Nat) => Finset.sum Finset.univ k
  let qInteger := fun j : Nat =>
    Finset.sum (Finset.range j) (fun a => ((q : K) ^ 2) ^ a)
  let QP := fun {s : Nat} (k : Fin s → Nat) =>
    Finset.prod Finset.univ (fun i : Fin s =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
  let quantumUnit (s : Nat) (k : Fin s → Nat) : IsUnit (QP k) := by
    apply isUnit_iff_ne_zero.mpr
    dsimp only [QP]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
    simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
      regular (j + 1) (Nat.succ_pos j)
  let e := fun {s : Nat} (k : Fin s → Nat) =>
    let cs := TauCeti.permCoxeterSystem (m k)
    let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
    let P := TauCeti.fiberSubgroup (fun x : Fin (m k) => (coordinates x).1)
    letI : Fintype ↥P := Fintype.ofFinite ↥P
    (↑((IsUnit.unit (quantumUnit s k))⁻¹) : K) •
      Finset.sum Finset.univ (fun p : ↥P =>
        (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
          TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
  let idempotent (s : Nat) (hs : 2 ≤ s) (k : Fin s → Nat) (hk : ∀ i : Fin s, 0 < k i) :
      IsIdempotentElem (e k) := by
    cases s with
    | zero => exact (Nat.not_succ_le_zero 1 hs).elim
    | succ u =>
      obtain ⟨he, _⟩ := (_root_.ParabolicSymmetrizer K q u hs k hk (quantumUnit (u + 1) k)).2.2
      exact he
  let blockInclusion := fun (a b : Nat) (x : H a) (y : H b) =>
    (TauCeti.TypeAHeckeAlgebra.stageEquiv K q (a + b)).symm
      (TauCeti.InfiniteTypeAHeckeAlgebra.blockIncl K q a b
        (TensorProduct.tmul K
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q a x)
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q b y)))
  ∀ (N : Nat) (hN : 2 ≤ N),
    let r := N + 1
    ∀ (n : Nat) (hn : N < n) (k : Fin n → Nat) (hk : ∀ i : Fin n, 0 < k i),
      Antitone k →
      let d := n - r
      let split : r + d = n := Nat.add_sub_of_le hn
      let blocks := fun i : Fin (r + d) => k (Fin.cast split i)
      let initialBlocks := fun i : Fin r => blocks (Fin.castAdd d i)
      let suffix := fun i : Fin d => blocks (Fin.natAdd r i)
      let strandSplit : m initialBlocks + m suffix = m k := by
        have hcount := Fin.sum_univ_add blocks
        have hcast := Fintype.sum_equiv (Fin.castOrderIso split).toEquiv blocks k (fun _ => rfl)
        exact Eq.trans hcount.symm hcast
      let cs := TauCeti.permCoxeterSystem (m initialBlocks)
      let prefixIndices : Set (Fin (m initialBlocks - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H (m initialBlocks) := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) initialBlocks
      let word : List (Fin (m initialBlocks - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m initialBlocks - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m initialBlocks - 1)))) (List.finRange r)
      let Gamma : Units (H (m initialBlocks)) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H (m initialBlocks) :=
        e initialBlocks * (↑Gamma : H (m initialBlocks)) * a * (↑(Gamma⁻¹) : H (m initialBlocks)) * e initialBlocks
      let included : H (m k) := AlgEquiv.cast (R := K) (A := H) strandSplit
        (blockInclusion (m initialBlocks) (m suffix) X (e suffix))
      let he := idempotent n (Nat.le_trans hN (Nat.le_of_lt hn)) k hk
      let A := IsIdempotentElem.Corner he
      letI : Algebra K A := cornerAlgebra K (H (m k)) (e k) he
      let U := PiTensorProduct K (fun _ : Fin (m k) => Finsupp (Fin N) K)
      let tensorBasis : U ≃ₗ[K] Finsupp (Fin (m k) → Fin N) K := by
        classical
        exact PiTensorProduct.ofFinsuppEquiv'
      let colourRev : Equiv.Perm (Fin (m k) → Fin N) :=
        Equiv.piCongrRight (fun _ : Fin (m k) => (Fin.revPerm : Equiv.Perm (Fin N)))
      let reverseWords : Finsupp (Fin (m k) → Fin N) K ≃ₗ[K] Finsupp (Fin (m k) → Fin N) K :=
        Finsupp.domLCongr colourRev
      let wordToTensor := LinearEquiv.trans reverseWords (LinearEquiv.symm tensorBasis)
      let π : H (m k) →ₐ[K] Module.End K U :=
        AlgHom.comp (AlgEquiv.toAlgHom (LinearEquiv.conjAlgEquiv K wordToTensor))
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q (n := m k))
      let ρ := cornerAction K (H (m k)) U π (e k) he
      ∃ Xn : A,
        Subtype.val Xn = included ∧
        let J := TwoSidedIdeal.span ({Xn} : Set A)
        TwoSidedIdeal.ker ρ = J ∧
        ∃ f : (TwoSidedIdeal.ringCon J).Quotient ≃ₐ[K] AlgHom.range ρ,
          ∀ x : A, Subtype.val (f (RingCon.mkₐ K (TwoSidedIdeal.ringCon J) x)) = ρ x
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
) :=
(FullKernelTower.reviewed_assembly FullKernelTower.concrete_split
    FullKernelProof.checkedHorizontalStripIntertwiner)
