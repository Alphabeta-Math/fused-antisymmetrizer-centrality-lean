import ExactBaseBridge
import AssemblyAudit

namespace FullKernelTower

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum

open private horizontalStripIntertwinerTarget normalizedBlocks stage_block_eq from FullKernelSupportAudit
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

open private normalizedBlocks_idempotent from FullKernelSupportAudit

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
    · simp only [Units.val_inv_eq_inv_val, IsUnit.unit_spec] <;> rfl
    · simp only [Units.val_inv_eq_inv_val, IsUnit.unit_spec, stage_block_eq, fullBaseGenerator, fullBaseWord, placeBlock] <;> rfl
  · intro N hN r n hn k hk hsort
    let q := Units.mk0 (RatFunc.X : RatFunc Complex) RatFunc.X_ne_zero
    let reg := ratFuncRegularity
    have hb := ratFunc_exact_base hN (takeBlocks k hn) (take_pos k hk hn)
    have hd := block_support_data q reg (hprojector q reg) horiz hN hn k hsort hk hb.1 hb.2
      (normalizedBlocks_idempotent q reg k)
    refine AssemblyAudit.2 N hN n hn k hk hsort ?_
    refine transport_data q reg _ _ ?_ ?_ hd
    · simp only [Units.val_inv_eq_inv_val, IsUnit.unit_spec] <;> rfl
    · simp only [Units.val_inv_eq_inv_val, IsUnit.unit_spec, stage_block_eq, fullBaseGenerator, fullBaseWord, placeBlock] <;> rfl

#print axioms FullKernelTower.reviewed_assembly

end FullKernelTower
