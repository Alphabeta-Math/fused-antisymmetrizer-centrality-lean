import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.BigOperators
import Mathlib.Tactic.NoncommRing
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

#print axioms AssemblyAudit
