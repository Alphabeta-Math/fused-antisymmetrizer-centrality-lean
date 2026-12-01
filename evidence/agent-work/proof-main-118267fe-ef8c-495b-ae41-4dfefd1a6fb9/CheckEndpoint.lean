import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.FusedAntisymmetrizerIdentification
import FusedCentrality.InverseLiftLengthTriangularity
import FusedCentrality.UniqueCollisionFreeDoubleCoset
import FusedCentrality.MackeyCollisionCancellation
import FusedCentrality.ParabolicDoubleCosetMatrices

set_option maxHeartbeats 2000000

private theorem inverseReplacementShuffleEq {r m : Nat} (hrm : r ≤ m)
    (g d : Equiv.Perm (Fin m))
    (hFirst : ∀ x : Fin m, x.val < r → g x = d x)
    (hBefore : StrictMonoOn d {x : Fin m | x.val < r})
    (hgAfter : StrictMonoOn g {x : Fin m | r ≤ x.val})
    (hdAfter : StrictMonoOn d {x : Fin m | r ≤ x.val}) :
    g = d := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have before : StrictMono (fun i : Fin r => d (Fin.castAdd l i)) :=
    fun i j hij => hBefore i.isLt j.isLt hij
  have after (w : Equiv.Perm (Fin (r + l)))
      (hw : StrictMonoOn w {x : Fin (r + l) | r ≤ x.val}) :
      StrictMono (fun j : Fin l => w (Fin.natAdd r j)) :=
    fun i j hij => hw (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (Nat.add_lt_add_left hij r)
  have hgBefore : StrictMono (fun i : Fin r => g (Fin.castAdd l i)) := by
    intro i j hij
    change g (Fin.castAdd l i) < g (Fin.castAdd l j)
    rw [hFirst (Fin.castAdd l i) i.isLt, hFirst (Fin.castAdd l j) j.isLt]
    exact before hij
  apply TauCeti.eq_of_isMinimalCosetRep_blockParabolicSet
    (TauCeti.isMinimalCosetRep_blockParabolicSet_iff.mpr ⟨hgBefore, after g hgAfter⟩)
    (TauCeti.isMinimalCosetRep_blockParabolicSet_iff.mpr ⟨before, after d hdAfter⟩)
  intro y
  constructor
  · intro hy
    have heq := hFirst (g.symm y) hy
    rw [g.apply_symm_apply] at heq
    rw [heq, d.symm_apply_apply]
    exact hy
  · intro hy
    have heq := hFirst (d.symm y) hy
    rw [d.apply_symm_apply] at heq
    rw [← heq, g.symm_apply_apply]
    exact hy

theorem InverseReplacementAfterSandwich : (
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      ∀ gamma : W,
        (∀ (x : Fin m) (hx : Fin.val x < r), gamma x = first ⟨Fin.val x, hx⟩) →
        StrictMonoOn gamma {x : Fin m | r ≤ Fin.val x} →
        let Gamma : Units H :=
          IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
        let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
        a * (↑(Gamma⁻¹) : H) * e = a * Tw (gamma⁻¹) * e ∧
        X = e * Tw gamma * a * Tw (gamma⁻¹) * e
) :=
(
by
  classical
  intro R _ q N r hr k hk m qInteger QP hQP H W cs length Tw coordinates first P e I a
    gamma hFirst hAfter Gamma X
  let block (x : Fin m) := (coordinates x).1
  let part (x : Fin m) := if x.val < r then (0 : Fin 2) else 1
  let B (i : Fin r) := Finset.univ.filter (fun x => block x = i)
  let A (j : Fin 2) := Finset.univ.filter (fun x => part x = j)
  let J := TauCeti.fiberSubgroup part
  -- Alphabeta Math, "Full quantum relative-norm proof", step 2 and manuscript §4.
  -- The compiled minimum is an existential witness. Identify it with the
  -- input gamma using the two-block shuffle criterion and uniqueness.
  obtain ⟨_, d₀, hdFirst, hdMono, hSurvives, hMin⟩ := UniqueCollisionFreeDoubleCoset N hr k hk
  have hrm : r ≤ m := calc
    r = ∑ _i : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, k i := Finset.sum_le_sum (fun i _ => hk i)
    _ = m := rfl
  have memFirst {x : Fin m} (hx : x.val < r) : x ∈ A 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left hx⟩
  have memAfter {x : Fin m} (hx : r ≤ x.val) : x ∈ A 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right (Nat.not_lt.mpr hx)⟩
  have hGamma : gamma = d₀ :=
    inverseReplacementShuffleEq hrm gamma d₀
      (fun x hx => (hFirst x hx).trans (hdFirst x hx).symm)
      (fun _ hx _ hy hxy => hdMono 0 (memFirst hx) (memFirst hy) hxy)
      hAfter (fun _ hx _ hy hxy => hdMono 1 (memAfter hx) (memAfter hy) hxy)
  obtain ⟨classify, hEntry, hRep⟩ := ParabolicDoubleCosetMatrices N hr k hk
  have vanishes (v : W) (hv : length v < length gamma) : a * Tw v * e = 0 := by
    have hvInv : length v⁻¹ < length d₀ := by
      rw [← hGamma]
      change cs.length v⁻¹ < cs.length gamma
      rw [cs.length_inv]
      exact hv
    have hOutside : DoubleCoset.mk P J v⁻¹ ≠ DoubleCoset.mk P J d₀ :=
      fun h => (Nat.not_lt.mpr (hMin v⁻¹ h).1) hvInv
    let α := classify (DoubleCoset.mk P J v⁻¹)
    have hRow (i : Fin r) :
        α.val i = (B i ∩ (A 0).map (Equiv.toEmbedding (v⁻¹ : W))).card := by
      have h := hEntry v⁻¹ 0 i
      change (if (0 : Fin 2) = 0 then α.val i else k i - α.val i) =
        (B i ∩ (A 0).map (Equiv.toEmbedding (v⁻¹ : W))).card at h
      rwa [ite_eq_left rfl] at h
    have hCollision : ∃ i : Fin r, 2 ≤ α.val i := by
      by_contra! hSmall
      exact hOutside ((hSurvives v⁻¹).mpr (fun i =>
        (hRow i).symm.trans_le (Nat.lt_succ_iff.mp (hSmall i))))
    obtain ⟨d, hd, hMono, hCells, _⟩ := hRep α
    have hClass : DoubleCoset.mk P J d = DoubleCoset.mk P J v⁻¹ :=
      hd.trans (classify.symm_apply_apply _)
    -- The table is for P–J classes. Invert the exact factors to use the
    -- J–P cancellation; the subgroup factors reverse order.
    obtain ⟨p, hp, j, hj, hFactor⟩ := DoubleCoset.eq.mp hClass
    have hReverse : v = j⁻¹ * d⁻¹ * p⁻¹ := by
      simpa only [inv_inv, mul_inv_rev, mul_assoc] using congrArg Inv.inv hFactor
    exact (MackeyCollisionCancellation R q N hr k hk hQP α d hMono hCells hCollision).2 v
      ⟨j⁻¹, J.inv_mem hj, p⁻¹, P.inv_mem hp, hReverse⟩
  -- Step 3 and manuscript Lemma 4.2. The compiled triangularity proof gives
  -- the strict length span. Check the sandwich kernel on its generators.
  let sandwich : H →ₗ[R] H :=
    { toFun := fun z => a * z * e
      map_add' := by intro x y; simp only [mul_add, add_mul]
      map_smul' := by intro c z; simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  have hSpan : Submodule.span R (Tw '' {v : W | length v < length gamma}) ≤ sandwich.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact LinearMap.mem_ker.mpr (vanishes v hv)
  have hDiff := InverseLiftLengthTriangularity R q N hr k hk hQP gamma hFirst hAfter
  have hZero : sandwich ((↑(Gamma⁻¹) : H) - Tw (gamma⁻¹)) = 0 :=
    LinearMap.mem_ker.mp (hSpan hDiff)
  have hSandwich : a * (↑(Gamma⁻¹) : H) * e = a * Tw (gamma⁻¹) * e := by
    rw [map_sub] at hZero
    exact sub_eq_zero.mp hZero
  refine ⟨hSandwich, ?_⟩
  -- FusedAntisymmetrizerIdentification connects Gamma to the source braid.
  -- Here the reviewed endpoint already defines Gamma by its value Tw gamma,
  -- so a separate appeal to the braid identification is unnecessary.
  change e * Tw gamma * a * (↑(Gamma⁻¹) : H) * e = e * Tw gamma * a * Tw (gamma⁻¹) * e
  simpa only [mul_assoc] using congrArg (fun z : H => (e * Tw gamma) * z) hSandwich
)

#print axioms TauCeti.isMinimalCosetRep_blockParabolicSet_iff
#print axioms TauCeti.eq_of_isMinimalCosetRep_blockParabolicSet
#print axioms FusedAntisymmetrizerIdentification
#print axioms InverseLiftLengthTriangularity
#print axioms UniqueCollisionFreeDoubleCoset
#print axioms MackeyCollisionCancellation
#print axioms ParabolicDoubleCosetMatrices
#print axioms InverseReplacementAfterSandwich
