import FusedCentrality.MinimalKernelGeneration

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
      let ρ := cornerAction K (H m) U π e he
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

#print axioms BaseConnectionAudit
