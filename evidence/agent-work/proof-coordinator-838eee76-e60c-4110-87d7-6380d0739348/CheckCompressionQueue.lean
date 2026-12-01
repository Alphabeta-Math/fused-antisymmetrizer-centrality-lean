import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.CentralRelativeNorm
import FusedCentrality.MackeyCollisionCancellation
import FusedCentrality.UniqueCollisionFreeDoubleCoset
import FusedCentrality.SurvivingNormSummand
import FusedCentrality.ParabolicCurlPoincareIndex
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.SurvivingParabolicIntersection
import FusedCentrality.FusedAntisymmetrizerIdentification
import FusedCentrality.ParabolicLengthAdditiveDecomposition

set_option maxHeartbeats 2000000

open TauCeti TauCeti.BraidGroup

-- Entirely local two-block connection. Neither block must be nonempty.
private theorem local_cut_fiber_eq_parabolic (r m : Nat) (hrm : r ≤ m) :
    fiberSubgroup (fun x : Fin m => if x.val < r then (0 : Fin 2) else 1) =
    (permCoxeterSystem m).parabolic
      {i | (if (strand i).val < r then (0 : Fin 2) else 1) =
        (if (strandSucc i).val < r then (0 : Fin 2) else 1)} := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have hI : {i : Fin (r+l-1) |
      (if (strand i).val < r then (0 : Fin 2) else 1) =
        (if (strandSucc i).val < r then (0 : Fin 2) else 1)} = blockParabolicSet r l := by
    ext i
    simp only [Set.mem_setOf_eq, val_strand, val_strandSucc, mem_blockParabolicSet]
    by_cases h : i.val < r <;> by_cases h' : i.val + 1 < r <;> simp [h, h'] <;> omega
  rw [hI, permCoxeterSystem_parabolic_blockParabolicSet]
  ext w
  rw [mem_fiberSubgroup, Equiv.Perm.mem_range_finSumPermHom_iff]
  apply forall_congr'
  intro x
  by_cases h : (w x).val < r <;> by_cases h' : x.val < r <;> simp [h, h']


private theorem exactCompression_shuffleEq {r m : Nat} (hrm : r ≤ m)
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
  -- The checked TauCeti shuffle declarations apply with tail size l,
  -- including l = 0. First-point agreement gives the inverse-part test.
  apply TauCeti.eq_of_isMinimalCosetRep_blockParabolicSet
    (TauCeti.isMinimalCosetRep_blockParabolicSet_iff.mpr ⟨hgBefore, after g hgAfter⟩)
    (TauCeti.isMinimalCosetRep_blockParabolicSet_iff.mpr ⟨before, after d hdAfter⟩)
  intro y
  constructor
  · intro hy
    have h := hFirst (g.symm y) hy
    rw [g.apply_symm_apply] at h
    rwa [h, d.symm_apply_apply]
  · intro hy
    have h := hFirst (d.symm y) hy
    rw [d.apply_symm_apply] at h
    rwa [← h, g.symm_apply_apply]

theorem ExactParabolicCompression : (
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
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
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let samePart : Fin m → Fin m → Prop :=
        fun x y => (Fin.val x < r ↔ Fin.val y < r)
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let J : Set (Fin (m - 1)) :=
        {i | samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let isRepresentative := CoxeterSystem.IsMinimalCosetRep cs J
      letI : DecidablePred isRepresentative := Classical.decPred isRepresentative
      let DJ := Finset.filter isRepresentative (Finset.univ : Finset W)
      let Z : H := Finset.sum DJ (fun d => Tw d * a * Tw (d⁻¹))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units H := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
      let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      e * Z * e = beta • X
) :=
((by
  classical
  intro R _ q N r hr k hk m qInteger QP hQP H W cs length Tw coordinates P e
    samePart I J a isRepresentative DJ Z b word Gamma X beta
  let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
  let Jgroup := TauCeti.fiberSubgroup part
  let dc := DoubleCoset.mk P Jgroup
  let first := fun i : Fin r => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
  let A := fun j : Fin 2 => Finset.univ.filter (fun x : Fin m => part x = j)
  have hrm : r ≤ m := calc
    r = ∑ _i : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, k i := Finset.sum_le_sum fun i _ => hk i
    _ = m := rfl
  have before (g : W) (h : ∀ j : Fin 2, StrictMonoOn g (A j : Set (Fin m))) :
      StrictMonoOn g {x : Fin m | x.val < r} := by
    intro x hx y hy hxy
    exact h 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left hx⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left hy⟩) hxy
  have after (g : W) (h : ∀ j : Fin 2, StrictMonoOn g (A j : Set (Fin m))) :
      StrictMonoOn g {x : Fin m | r ≤ x.val} := by
    intro x hx y hy hxy
    exact h 1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right (not_lt_of_ge hx)⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right (not_lt_of_ge hy)⟩) hxy

  -- Alphabeta Math, “Full quantum relative-norm proof,” steps 2 and 4.
  -- Use the intersection theorem's shuffle for reindexing. The all-ones
  -- classification and the braid-word theorem supply their own witnesses.
  obtain ⟨gamma, hfirst, hmono, hK, hfactor, _⟩ :=
    SurvivingParabolicIntersection N hr k hk
  obtain ⟨_, g, hgfirst, hgmono, hfree, _⟩ := UniqueCollisionFreeDoubleCoset N hr k hk
  have hfirst' : ∀ (x : Fin m) (hx : x.val < r), gamma x = first ⟨x.val, hx⟩ := hfirst
  have hg : g = gamma :=
    exactCompression_shuffleEq hrm g gamma
      (fun x hx => (hgfirst x hx).trans (hfirst' x hx).symm)
      (before gamma hmono) (after g hgmono) (after gamma hmono)
  rw [hg] at hfree
  obtain ⟨gWord, hWordFirst, hWordAfter, hWordLift, _⟩ :=
    FusedAntisymmetrizerIdentification R q N hr k hk hQP
  have hgWord : gWord = gamma :=
    exactCompression_shuffleEq hrm gWord gamma
      (fun x hx => (hWordFirst x hx).trans (hfirst' x hx).symm)
      (before gamma hmono) hWordAfter (after gamma hmono)
  let G : Units H := IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
  have hunit : G = Gamma := by
    apply Units.ext
    calc
      (↑G : H) = Tw gamma := IsUnit.unit_spec _
      _ = Tw gWord := congrArg Tw hgWord.symm
      _ = (↑Gamma : H) := hWordLift

  -- Use the registered two-block parabolic identification through its
  -- length-decomposition endpoint. Its TauCeti adapter permits an empty
  -- second part. The identification transports minimum length modulo the
  -- fiber subgroup to the Coxeter predicate defining DJ.
  let JIndices : Set (Fin (m - 1)) :=
    {i | part (TauCeti.BraidGroup.strand i) = part (TauCeti.BraidGroup.strandSucc i)}
  have hIndices : J = JIndices := by
    ext i
    let x := TauCeti.BraidGroup.strand i
    let y := TauCeti.BraidGroup.strandSucc i
    change (x.val < r ↔ y.val < r) ↔ part x = part y
    by_cases hx : x.val < r <;> by_cases hy : y.val < r <;> simp [part, hx, hy]
  have hJ : Jgroup = cs.parabolic JIndices := local_cut_fiber_eq_parabolic r m hrm
  have hJ' : Jgroup = cs.parabolic J := by rw [hIndices]; exact hJ
  have hDJ (d : W) : d ∈ DJ ↔ ∀ v ∈ Jgroup, length d ≤ length (d * v) := by
    change d ∈ Finset.filter _ Finset.univ ↔ _
    rw [Finset.mem_filter, hJ']
    exact ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩

  let term := fun d : W => e * Tw d * a * Tw (d⁻¹) * e
  have hkill (w : W) (hw : dc w ≠ dc gamma) : term w = 0 := by
    -- Step 2 obtains the count row from the registered matrix theorem,
    -- whose classification uses the owner's ParabolicOrbitTableClassification.
    obtain ⟨classify, htable, hcanonical⟩ := ParabolicDoubleCosetMatrices N hr k hk
    let alpha := classify (dc w)
    have hcollision : ∃ i : Fin r, 2 ≤ alpha.val i := by
      by_contra! hno
      apply hw
      apply (hfree w).mpr
      intro i
      let cell := (Finset.univ.filter (fun x => (coordinates x).1 = i) ∩
        (A 0).map (Equiv.toEmbedding w)).card
      have h := htable w 0 i
      change (if (0 : Fin 2) = 0 then alpha.val i else k i - alpha.val i) = cell at h
      rw [ite_eq_left rfl] at h
      exact h.symm.trans_le (Nat.lt_succ_iff.mp (hno i))
    obtain ⟨d, hd, hdMono, hdCells, _, _⟩ := hcanonical alpha
    have hdc : dc d = dc w := hd.trans (classify.symm_apply_apply _)
    -- DoubleCoset.eq writes w as p * d * j in this orientation.
    have hz := (MackeyCollisionCancellation R q N hr k hk hQP alpha d
      hdMono hdCells hcollision).1 w (DoubleCoset.eq.mp hdc)
    change (e * Tw w * a) * Tw (w⁻¹) * e = 0
    rw [hz, zero_mul, zero_mul]

  -- Step 4 and Proposition 5.1. Reindex the surviving DJ filter by
  -- right multiplication by gamma. Keep both finite filters symbolic.
  let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) Jgroup
  let Kfix := P ⊓ fixingSubgroup W (Set.range first)
  change K = Kfix at hK
  let isU := fun u : W => u ∈ P ∧ ∀ v ∈ Kfix, length u ≤ length (u * v)
  let U := @Finset.filter W isU (Classical.decPred isU) Finset.univ
  have hU (u : W) : u ∈ U ↔ isU u := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
  let D := DJ.filter (fun d => dc d = dc gamma)
  let shift : W ↪ W := ⟨fun u => u * gamma, fun _ _ h => mul_right_cancel h⟩
  have hmem (d : W) : d ∈ D ↔ ∃ u ∈ U, shift u = d := by
    change d ∈ Finset.filter _ DJ ↔ _
    rw [Finset.mem_filter, hDJ, and_comm]
    exact (hfactor d).trans (by
      change (∃ u ∈ P, (∀ v ∈ K, length u ≤ length (u * v)) ∧ d = u * gamma) ↔ _
      rw [hK]
      simp only [hU, isU, shift]
      exact ⟨fun ⟨u, hu, hmin, he⟩ => ⟨u, ⟨hu, hmin⟩, he.symm⟩,
        fun ⟨u, ⟨hu, hmin⟩, he⟩ => ⟨u, hu, hmin, he.symm⟩⟩)
  have hmap : D = U.map shift := by
    ext d
    exact (hmem d).trans Finset.mem_map.symm
  have hD : D ⊆ DJ := Finset.filter_subset _ _
  have hnorm : e * Z * e = ∑ d ∈ DJ, term d := by
    change e * (∑ d ∈ DJ, Tw d * a * Tw (d⁻¹)) * e = _
    simp only [Finset.mul_sum, Finset.sum_mul, term, mul_assoc]
  have hterm (u : W) (hu : u ∈ U) : term (shift u) = (q : R) ^ (2 * length u) • X := by
    obtain ⟨huP, huMin⟩ := (hU u).mp hu
    have huMin' : ∀ v ∈ K, length u ≤ length (u * v) := by rwa [hK]
    obtain ⟨hprod, hscalar⟩ :=
      SurvivingNormSummand R q N hr k hk hQP gamma hfirst' (after gamma hmono) u huP huMin'
    have hS : term (shift u) = (q : R) ^ (2 * length u) •
        (e * (↑G : H) * a * (↑(G⁻¹) : H) * e) := hprod.trans hscalar
    rw [hunit] at hS
    exact hS

  -- Step 3 is used through SurvivingNormSummand, where the inverse
  -- replacement has both sandwiches. The curl index supplies the weight
  -- in Step 4. CentralRelativeNorm is used at the subsequent corner
  -- centrality step of the paper, after this scalar identity is available.
  -- CP, arXiv:2001.11372v1, proof of Proposition 9.5(1), calls a generator
  -- of a one-dimensional semisimple ideal a minimal central idempotent.
  -- At q = 1 and k = (1, 1), the sign generator 1 - s squares to 2(1 - s).
  -- The corrected claim is that the generator is a nonzero scalar multiple
  -- of a minimal central idempotent. Here the unnormalized sum is kept
  -- throughout, and the curl index gives the required scalar directly.
  have hindex : (∑ u ∈ U, (q : R) ^ (2 * length u)) = beta :=
    (ParabolicCurlPoincareIndex R q N hr k hk hQP).1
  calc
    e * Z * e = ∑ d ∈ DJ, term d := hnorm
    _ = ∑ d ∈ D, term d := (Finset.sum_subset hD fun d hd hnot =>
      hkill d (fun hc => hnot (Finset.mem_filter.mpr ⟨hd, hc⟩))).symm
    _ = ∑ u ∈ U, term (shift u) := by rw [hmap, Finset.sum_map]
    _ = ∑ u ∈ U, (q : R) ^ (2 * length u) • X := Finset.sum_congr rfl hterm
    _ = beta • X := by rw [← Finset.sum_smul, hindex]))

#print axioms ExactParabolicCompression
