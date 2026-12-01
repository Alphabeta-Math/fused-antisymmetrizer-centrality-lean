import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ParabolicLengthAdditiveDecomposition
import FusedCentrality.CollisionSimpleIntertwining
import FusedCentrality.ParabolicSymmetrizer
import FusedCentrality.ParabolicAntisymmetrizer
import FusedCentrality.BlockParameterUnits
import FusedCentrality.HeckeInversionAntiAutomorphism

set_option maxHeartbeats 2000000

theorem MackeyCollisionCancellation : (
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if Fin.val x < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let inDoubleCoset := fun (L K : Subgroup W) (d w : W) =>
      ∃ p ∈ L, ∃ j ∈ K, w = p * d * j
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let Counts := {α : Fin r → Nat //
        (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
      ∀ (α : Counts) (d : W),
        let selected := fun i : Fin r =>
          Finset.filter (fun x => Fin.val (blockCoordinates x).2 < Subtype.val α i) (B i)
        (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) →
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected i ∧
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected i) →
        (∃ i : Fin r, 2 ≤ Subtype.val α i) →
        (∀ w : W, inDoubleCoset P J d w →
          e * Tw w * a = 0) ∧
        (∀ v : W, inDoubleCoset J P d⁻¹ v →
          a * Tw v * e = 0)
) :=
(by
  classical
  intro R instR q N r hr k hk m W coords block part B A P J inDoubleCoset
    qInteger QP hQP H cs length Tw e I a Counts α d selected hmono hcells hcollision
  let JIndices : Set (Fin (m - 1)) :=
    {i | part (TauCeti.BraidGroup.strand i) = part (TauCeti.BraidGroup.strandSucc i)}
  obtain ⟨_, hJ, representative, hrep, hLift⟩ :=
    ParabolicLengthAdditiveDecomposition N hr k hk
  obtain ⟨hRepMono, hRepCells, _, _, hFactor, _⟩ := hrep α
  change J = cs.parabolic JIndices at hJ
  -- Xiao §7.2, steps 1–2, and manuscript Eq. (8): the cells specify the
  -- target set of each part, and increasing enumeration fixes its matching.
  -- This identifies the endpoint's d with the factorization supplier's choice.
  have hMap (j : Fin 2) :
      (A j).map (Equiv.toEmbedding d) =
        (A j).map (Equiv.toEmbedding (representative α)) := by
    ext x
    have hcell :
        B (block x) ∩ (A j).map (Equiv.toEmbedding d) =
          B (block x) ∩ (A j).map (Equiv.toEmbedding (representative α)) := by
      fin_cases j
      · exact ((hcells (block x)).1).trans ((hRepCells (block x)).1).symm
      · exact ((hcells (block x)).2).trans ((hRepCells (block x)).2).symm
    have hx : x ∈ B (block x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    simpa only [Finset.mem_inter, hx, true_and] using Finset.ext_iff.mp hcell x
  have hCanonical : d = representative α := by
    apply Equiv.ext
    intro x
    let j := part x
    let enumerate := (A j).orderIsoOfFin rfl
    let target := (A j).map (Equiv.toEmbedding (representative α))
    have hCard : target.card = (A j).card := Finset.card_map _
    have ordered (v : W) (hv : StrictMonoOn v (A j : Set (Fin m)))
        (h : (A j).map (Equiv.toEmbedding v) = target) :
        (fun n => v (enumerate n)) = target.orderEmbOfFin hCard := by
      apply Finset.orderEmbOfFin_unique hCard
      · intro n
        rw [← h]
        exact Finset.mem_map.mpr ⟨_, (enumerate n).property, rfl⟩
      · intro s t hst
        exact hv (enumerate s).property (enumerate t).property (enumerate.strictMono hst)
    have hEq := (ordered d (hmono j) (hMap j)).trans
      (ordered (representative α) (hRepMono j) rfl).symm
    have hx : x ∈ A j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    simpa only [enumerate.apply_symm_apply] using congrFun hEq (enumerate.symm ⟨x, hx⟩)

  let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
  let signWeight : R := -(↑(q⁻¹) : R)
  have hSamePart (x y : Fin m) :
      (x.val < r ↔ y.val < r) ↔ part x = part y := by
    by_cases hx : x.val < r <;> by_cases hy : y.val < r <;> simp [part, hx, hy]
  have hJIndices :
      {i : Fin (m - 1) |
        ((TauCeti.BraidGroup.strand i).val < r ↔
          (TauCeti.BraidGroup.strandSucc i).val < r)} = JIndices :=
    Set.ext fun i => hSamePart _ _
  have hSignAction :
      (∀ i ∈ I, T i * a = signWeight • a ∧ a * T i = signWeight • a) ∧
      a ∈ TauCeti.TypeAHeckeAlgebra.parabolic q JIndices ∧
      (∀ b : TauCeti.TypeAHeckeAlgebra.parabolic q JIndices, Commute a (b : H)) := by
    rw [← hJIndices]
    exact ParabolicAntisymmetrizer R q N hr k hk hQP
  obtain ⟨hSymSimple, hSymLift, _⟩ := ParabolicSymmetrizer R q N hr k hk hQP

  -- CollisionSimpleIntertwining implements step 1.2 of Alphabeta Math's
  -- “Parabolic minimal representatives and length additivity” for the two
  -- ascents. Its initial-fiber characterization places the right index in I.
  obtain ⟨i, hi⟩ := hcollision
  obtain ⟨u, v, _, _, _, _, huP, hvInitial, huv, hLeft, hRight⟩ :=
    CollisionSimpleIntertwining N hr k hk α d hmono hcells i hi
  have hvI : v ∈ I := (collisionSimple_mem_initialFiber_iff (m := m) (r := r) v).mp hvInitial
  change length (cs.simple u * d) = length (cs.simple u) + length d at hLeft
  change length (d * cs.simple v) = length d + length (cs.simple v) at hRight
  -- Alphabeta Math's reduced-word multiplication, steps 1.1 and 2.1.
  -- The two length equalities justify concatenation in the pinned type-A
  -- product. The historical generic product concerns a different algebra.
  have hIntertwine : T u * Tw d = Tw d * T v := by
    calc
      T u * Tw d = Tw (cs.simple u * d) := by
        simpa only [TauCeti.TypeAHeckeAlgebra.Tw_simple] using
          (TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw (q := q) cs hLeft)
      _ = Tw (d * cs.simple v) := congrArg Tw huv
      _ = Tw d * T v := by
        simpa only [TauCeti.TypeAHeckeAlgebra.Tw_simple] using
          (TauCeti.TypeAHeckeAlgebra.Tw_mul_Tw (q := q) cs hRight).symm

  -- Lemma 4.1's scalar comparison. Only a collision forces the length-two
  -- block factor, so the unit argument needs no extra restriction on q.
  let sandwich := e * Tw d * a
  have hEigen : (q : R) • sandwich = signWeight • sandwich := by
    have hSym : e * T u = (q : R) • e := (hSymSimple u huP).2
    have hSign := (hSignAction.1 v hvI).1
    calc
      (q : R) • sandwich = ((q : R) • e) * Tw d * a := by
        simp only [sandwich, smul_mul_assoc]
      _ = (e * T u) * Tw d * a := by rw [hSym]
      _ = e * (T u * Tw d) * a := by rw [mul_assoc e (T u) (Tw d)]
      _ = e * (Tw d * T v) * a := by rw [hIntertwine]
      _ = (e * Tw d) * (T v * a) := by simp only [mul_assoc]
      _ = signWeight • sandwich := by rw [hSign, mul_smul_comm]
  have hUnit : IsUnit ((q : R) + (↑(q⁻¹) : R)) :=
    ((BlockParameterUnits R q N hr k hk hQP).2.2 ⟨i, hi.trans (α.property.1 i)⟩).2
  have hAnnihilate : ((q : R) + (↑(q⁻¹) : R)) • sandwich = 0 := by
    rw [add_smul, hEigen]
    simp only [signWeight, neg_smul, neg_add_cancel]
  have hSandwich : e * Tw d * a = 0 := hUnit.smul_eq_zero.mp hAnnihilate

  -- Eq. (9) gives the length-additive factors after DoubleCoset.eq transports
  -- the given group factors into the quotient fiber. The verified commutation
  -- in the full J parabolic also accounts for the implicit commutation
  -- with j₁ from the two-sided sign action in the manuscript's split.
  -- The supplier's product clause applies at every q with QP a unit.
  have hForward (w : W) (hw : inDoubleCoset P J d w) : e * Tw w * a = 0 := by
    have hwClass : DoubleCoset.mk P J w = DoubleCoset.mk P J (representative α) :=
      (DoubleCoset.eq.mpr hw).symm.trans (congrArg (DoubleCoset.mk P J) hCanonical)
    obtain ⟨p, j, hjoint⟩ := hFactor w hwClass
    have hTw : Tw w = Tw p * Tw d * Tw j := by
      rw [hCanonical]
      exact (hLift R q hQP).1 α w p j hjoint
    have hp : p ∈ P := hjoint.1
    have hj : j ∈ J := hjoint.2.2.1
    have hjParabolic : j ∈ cs.parabolic JIndices := hJ ▸ hj
    have hTwJ : Tw j ∈ TauCeti.TypeAHeckeAlgebra.parabolic q JIndices :=
      TauCeti.TypeAHeckeAlgebra.Tw_mem_parabolic cs hjParabolic
    have haJ : a * Tw j = Tw j * a := (hSignAction.2.2 ⟨Tw j, hTwJ⟩).eq
    have hpSym : e * Tw p = (q : R) ^ length p • e := (hSymLift p hp).2
    calc
      e * Tw w * a = (e * Tw p) * Tw d * (Tw j * a) := by
        rw [hTw]
        simp only [mul_assoc]
      _ = ((q : R) ^ length p • e) * Tw d * (a * Tw j) := by rw [hpSym, haJ]
      _ = ((q : R) ^ length p • (e * Tw d * a)) * Tw j := by
        simp only [smul_mul_assoc, mul_assoc]
      _ = 0 := by rw [hSandwich, smul_zero, zero_mul]

  -- Lemma 4.1's reverse assertion uses inversion on the explicit subgroup
  -- factors and the registered reversal fixing both endpoint elements.
  obtain ⟨reverse, hReverseTw, hReverseA, hReverseE⟩ :=
    HeckeInversionAntiAutomorphism R q N hr k hk hQP
  change (∀ w : W, reverse (Tw w) = MulOpposite.op (Tw w⁻¹)) at hReverseTw
  change reverse a = MulOpposite.op a at hReverseA
  change reverse e = MulOpposite.op e at hReverseE
  refine ⟨hForward, ?_⟩
  intro v hv
  obtain ⟨j, hj, p, hp, heq⟩ := hv
  have hvInv : inDoubleCoset P J d v⁻¹ :=
    ⟨p⁻¹, P.inv_mem hp, j⁻¹, J.inv_mem hj, by
      rw [heq]
      simp only [mul_inv_rev, inv_inv, mul_assoc]⟩
  have hz := congrArg (fun x : H => MulOpposite.unop (reverse x)) (hForward v⁻¹ hvInv)
  simpa only [map_mul, hReverseTw, hReverseA, hReverseE, inv_inv, map_zero,
    MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, mul_assoc] using hz
)

#print axioms MackeyCollisionCancellation
