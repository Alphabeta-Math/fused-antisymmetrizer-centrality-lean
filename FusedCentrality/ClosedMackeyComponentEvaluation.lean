import Mathlib
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.TypedHeckeCurlEvaluation
import FusedCentrality.ParabolicLengthAdditiveDecomposition
import FusedCentrality.ParabolicSymmetrizer
import FusedCentrality.BalancedTensorUniversalProperty
import FusedCentrality.ExactParabolicCompression
import FusedCentrality.FusedAntisymmetrizerIdentification
import FusedCentrality.ParabolicDoubleCosetMatrices

set_option maxHeartbeats 2000000

open scoped BigOperators

private theorem closedMackey_project_mul {R : Type*} [CommRing R] (q : Units R)
    {m : ℕ} (Q : Set (Fin (m - 1)))
    {C : Type*} [DecidableEq C] (tag : Equiv.Perm (Fin m) → C) (c : C)
    (hstep : ∀ i ∈ Q, ∀ w, tag (w * (TauCeti.permCoxeterSystem m).simple i) = tag w) :
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let cs := TauCeti.permCoxeterSystem m
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let project := Module.Basis.constr (TauCeti.TypeAHeckeAlgebra.basisTw q cs) R
      (fun w => if tag w = c then Tw w else 0)
    ∀ (u : H) (b : TauCeti.TypeAHeckeAlgebra.parabolic q Q),
      project (u * b.val) = project u * b.val := by
  open TauCeti.TypeAHeckeAlgebra in
  intro H cs Tw project u b
  have hproject (w : Equiv.Perm (Fin m)) :
      project (Tw w) = if tag w = c then Tw w else 0 := by
    simpa only [Tw, coe_basisTw] using
      (Module.Basis.constr_basis (basisTw q cs) R
        (fun w => if tag w = c then Tw w else 0) w)
  -- Steps 2.1 and 3.1 of Alphabeta Math's standard-basis proof identify
  -- the positive lifts and establish basis independence. Use the compiled
  -- basis for the actual type-A algebra. Steps 2.1 and 3.1 of the
  -- reduced-word proof give the right ascent and descent formulas. Both
  -- terms in the descent case preserve the double-coset label at every q.
  -- https://alphabetamath.cc/item/thm-hh-generic-coxeter-hecke-standard-basis
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  have hgen (i : Fin (m - 1)) (hi : i ∈ Q) (u : H) :
      project (u * T q i) = project u * T q i := by
    let mul : H →ₗ[R] H := LinearMap.mulRight R (T q i)
    have heq : (project : H →ₗ[R] H).comp mul = mul.comp project := by
      apply (basisTw q cs).ext
      intro w
      simp only [LinearMap.comp_apply, coe_basisTw, mul, LinearMap.mulRight_apply]
      have htag := hstep i hi w
      change tag (w * cs.simple i) = tag w at htag
      change project (Tw w * T q i) = project (Tw w) * T q i
      by_cases hdesc : cs.IsRightDescent w i
      · have hmul : Tw w * T q i =
            ((q : R) - ↑q⁻¹) • Tw w + Tw (w * cs.simple i) :=
          Tw_mul_T_of_isRightDescent cs hdesc
        rw [hmul]
        simp only [map_add, map_smul, hproject, htag]
        split_ifs <;> simp only [hmul, smul_zero, add_zero, zero_mul]
      · have hmul : Tw w * T q i = Tw (w * cs.simple i) :=
          Tw_mul_T_of_not_isRightDescent cs hdesc
        rw [hmul, hproject, hproject, htag]
        split_ifs <;> simp only [hmul, zero_mul]
    exact DFunLike.congr_fun heq u
  have hb : b.val ∈ Algebra.adjoin R (T q '' Q) := by
    rw [← parabolic_def]
    exact b.property
  -- Extend the generator calculation along the actual parabolic adjoin
  -- presentation, as in reduced-word independence, step 4.1.
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  refine Algebra.adjoin_induction (p := fun x _ => ∀ v : H, project (v * x) = project v * x)
    ?_ ?_ ?_ ?_ hb u
  · rintro _ ⟨i, hi, rfl⟩
    exact hgen i hi
  · intro t v
    have hc (x : H) : x * algebraMap R H t = t • x :=
      (Algebra.commutes t x).symm.trans (Algebra.smul_def t x).symm
    rw [hc, hc, map_smul]
  · intro x y hx hy ihx ihy v
    simp only [mul_add, map_add, ihx v, ihy v]
  · intro x y hx hy ihx ihy v
    simp only [← mul_assoc, ihx, ihy]

private theorem closedMackey_shuffle_eq {r m : ℕ} (hrm : r ≤ m)
    (g d : Equiv.Perm (Fin m))
    (hBeforeG : StrictMonoOn g {x : Fin m | x.val < r})
    (hBeforeD : StrictMonoOn d {x : Fin m | x.val < r})
    (hAfterG : StrictMonoOn g {x : Fin m | r ≤ x.val})
    (hAfterD : StrictMonoOn d {x : Fin m | r ≤ x.val})
    (hImage : ∀ y : Fin m, (g.symm y).val < r ↔ (d.symm y).val < r) : g = d := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrm
  have sorted (w : Equiv.Perm (Fin (r + l)))
      (hBefore : StrictMonoOn w {x : Fin (r + l) | x.val < r})
      (hAfter : StrictMonoOn w {x : Fin (r + l) | r ≤ x.val}) :
      CoxeterSystem.IsMinimalCosetRep (TauCeti.permCoxeterSystem (r + l))
        (TauCeti.blockParabolicSet r l) w :=
    TauCeti.isMinimalCosetRep_blockParabolicSet_iff.mpr
      ⟨fun i j hij => hBefore i.isLt j.isLt hij,
        fun i j hij => hAfter (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          (Nat.add_lt_add_left hij r)⟩
  exact TauCeti.eq_of_isMinimalCosetRep_blockParabolicSet
    (sorted g hBeforeG hAfterG) (sorted d hBeforeD hAfterD) hImage

private theorem closedMackey_block_card {r : ℕ} (k : Fin r → ℕ) (i : Fin r) :
    (Finset.univ.filter (fun x : Fin (∑ j, k j) =>
      ((finSigmaFinEquiv (n := k)).symm x).1 = i)).card = k i := by
  classical
  let e := (finSigmaFinEquiv (n := k)).symm
  change (Finset.univ.filter (fun x => (e x).1 = i)).card = k i
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr
    ((e.subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype i))).trans
      (Fintype.card_fin (k i))

private theorem closedMackey_count_properties {r : ℕ} (k : Fin r → ℕ)
    (hrm : r ≤ ∑ j, k j) (w : Equiv.Perm (Fin (∑ j, k j))) :
    let block := fun x : Fin (∑ j, k j) => ((finSigmaFinEquiv (n := k)).symm x).1
    let blocks := fun i => Finset.univ.filter (fun x => block x = i)
    let first := Finset.univ.filter (fun x : Fin (∑ j, k j) => x.val < r)
    let count := fun i => (blocks i ∩ first.map w.toEmbedding).card
    (∀ i, count i ≤ k i) ∧ ∑ i, count i = r := by
  classical
  intro block blocks first count
  constructor
  · intro i
    calc
      count i ≤ (blocks i).card := Finset.card_le_card Finset.inter_subset_left
      _ = k i := closedMackey_block_card k i
  · have hcard : (first.map w.toEmbedding).card = r := by
      rw [Finset.card_map]
      simp only [first, Fin.card_filter_val_lt, Nat.min_eq_right hrm]
    rw [Finset.card_eq_sum_card_fiberwise (f := block) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (block x))] at hcard
    calc
      _ = ∑ i : Fin r, ((first.map w.toEmbedding).filter (fun x => block x = i)).card := by
        apply Finset.sum_congr rfl
        intro i _
        change (blocks i ∩ first.map w.toEmbedding).card =
          ((first.map w.toEmbedding).filter (fun x => block x = i)).card
        apply congrArg Finset.card
        ext x
        simp only [blocks, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact and_comm
      _ = r := hcard

theorem ClosedMackeyComponentEvaluation : (
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun t => ((q : R) ^ 2) ^ t)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let block := fun x : Fin m => (blockCoordinates x).1
      let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
      let blocks := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
      let parts := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
      let P := TauCeti.fiberSubgroup block
      let J := TauCeti.fiberSubgroup part
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let JIndices : Set (Fin (m - 1)) := {i |
        (Fin.val (TauCeti.BraidGroup.strand i) < r ↔
          Fin.val (TauCeti.BraidGroup.strandSucc i) < r)}
      let B := TauCeti.TypeAHeckeAlgebra.parabolic q JIndices
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      letI : Fintype P := Fintype.ofFinite P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : P =>
          (q : R) ^ CoxeterSystem.length cs (Subtype.val p) • Tw (Subtype.val p))
      let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum
        (q := q) cs I (-(↑(q⁻¹) : R))
      let D := CoxeterSystem.IsMinimalCosetRep cs JIndices
      letI : DecidablePred D := Classical.decPred D
      let DJ := Finset.filter D (Finset.univ : Finset W)
      let Z := Finset.sum DJ (fun w => Tw w * a * Tw (w⁻¹))
      let β := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let Counts := {α : Fin r → Nat //
        (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
      letI : Finite Counts := Finite.of_injective
        (fun α : Counts => fun i : Fin r =>
          (⟨α.val i, Nat.lt_succ_of_le (α.property.1 i)⟩ : Fin (k i + 1)))
        (fun _ _ h => Subtype.ext (funext (fun i =>
          congrArg Fin.val (congrFun h i))))
      letI : Fintype Counts := Fintype.ofFinite Counts
      let transversal : Counts := ⟨fun _ => 1, fun i => Nat.succ_le_of_lt (hk i), by
        simp⟩
      let selected := fun (α : Counts) (i : Fin r) =>
        Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (blocks i)
      let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
        DoubleCoset.mk P J
      letI : DecidableEq (DoubleCoset.Quotient (P : Set W) (J : Set W)) :=
        Classical.decEq _
      let F := Finsupp (H × H) Int
      let gen : H × H → F := fun p => Finsupp.single p 1
      let rels : AddSubgroup F := AddSubgroup.closure
        {x | (∃ (u u' v : H), x = gen (u + u', v) - gen (u, v) - gen (u', v)) ∨
          (∃ (u v v' : H), x = gen (u, v + v') - gen (u, v) - gen (u, v')) ∨
          (∃ (b : B) (u v : H), x = gen (u * b.val, v) - gen (u, b.val * v))}
      let Tensor := HasQuotient.Quotient F rels
      let pure : H → H → Tensor := fun u v => QuotientAddGroup.mk' rels (gen (u, v))
      let omega := Finset.sum DJ (fun w => pure (Tw w) (Tw (w⁻¹)))
      ∃ d : Counts → W,
        (∀ α : Counts,
          (∀ j : Fin 2, StrictMonoOn (d α) (parts j : Set (Fin m))) ∧
          (∀ i : Fin r,
            blocks i ∩ Finset.map (Equiv.toEmbedding (d α)) (parts 0) = selected α i ∧
            blocks i ∩ Finset.map (Equiv.toEmbedding (d α)) (parts 1) =
              blocks i \ selected α i)) ∧
        let Γ := IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs (d transversal))
        let X := e * (Γ : H) * a * (↑(Γ⁻¹) : H) * e
        let project := fun α : Counts =>
          Module.Basis.constr (TauCeti.TypeAHeckeAlgebra.basisTw q cs) R
            (fun w => if doubleCoset w = doubleCoset (d α) then Tw w else 0)
        let partialNorm := fun α : Counts =>
          Finset.sum (Finset.filter (fun w => doubleCoset w = doubleCoset (d α)) DJ)
            (fun w => e * Tw w * a * Tw (w⁻¹) * e)
        let eCoupon := LinearMap.mulRight H e
        ∃ (left : H →+* AddMonoid.End Tensor)
          (right : MulOpposite H →+* AddMonoid.End Tensor)
          (cup : AddMonoidHom H Tensor)
          (projectFirst : Counts → AddMonoid.End Tensor)
          (insert : AddMonoid.End Tensor)
          (cap : AddMonoidHom Tensor H)
          (component : Counts → LinearMap (RingHom.id H) H H),
          (∀ (h u v : H), left h (pure u v) = pure (h * u) v) ∧
          (∀ (h u v : H), right (MulOpposite.op h) (pure u v) = pure u (v * h)) ∧
          (∀ h k : H, Commute (left h) (right (MulOpposite.op k))) ∧
          (∀ h : H, cup h = left h omega) ∧
          (∀ h k : H,
            cup (h * k) = left h (cup k) ∧
            cup (k * h) = right (MulOpposite.op h) (cup k)) ∧
          (∀ (α : Counts) (u v : H),
            projectFirst α (pure u v) = pure (project α u) v) ∧
          (∀ u v : H, insert (pure u v) = pure (u * a) v) ∧
          (∀ u v : H, cap (pure u v) = u * v) ∧
          (∀ (h : H) (x : Tensor),
            insert (left h x) = left h (insert x) ∧
            insert (right (MulOpposite.op h) x) = right (MulOpposite.op h) (insert x)) ∧
          (∀ (h : H) (x : Tensor),
            cap (left h x) = h * cap x ∧
            cap (right (MulOpposite.op h) x) = cap x * h) ∧
          (∀ (α : Counts) (h : H),
            component α h = eCoupon (cap (insert (left (eCoupon h) (projectFirst α (cup 1)))))) ∧
          (∀ α : Counts, component α = LinearMap.mulRight H (partialNorm α)) ∧
          LinearMap.mulRight H (e * Z * e) = Finset.sum Finset.univ component ∧
          Finset.sum Finset.univ component = β • LinearMap.mulRight H X
) :=
((by
  classical
  intro R _ q N r hr k hk m qInteger QP hQP H W cs blockCoordinates block part
    blocks parts P J I JIndices B Tw e a D DJ Z β Counts transversal selected
    doubleCoset F gen rels Tensor pure omega
  let _ : Finite Counts := Finite.of_injective
    (fun α : Counts => fun i : Fin r =>
      (⟨α.val i, Nat.lt_succ_of_le (α.property.1 i)⟩ : Fin (k i + 1)))
    (fun _ _ h => Subtype.ext (funext (fun i => congrArg Fin.val (congrFun h i))))
  let _ : Fintype Counts := Fintype.ofFinite Counts
  have hsame (x y : Fin m) : part x = part y ↔ (x.val < r ↔ y.val < r) := by
    by_cases hx : x.val < r <;> by_cases hy : y.val < r <;> simp [part, hx, hy]
  obtain ⟨_, hJ, d, hd, _⟩ := ParabolicLengthAdditiveDecomposition.{0} N hr k hk
  have hJindices : J = cs.parabolic JIndices := by
    change J = cs.parabolic {i | _}
    convert hJ using 2
    ext i
    exact (hsame (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)).symm
  have hsection (α : Counts) :
      (∀ j : Fin 2, StrictMonoOn (d α) (parts j : Set (Fin m))) ∧
      (∀ i : Fin r, blocks i ∩ (parts 0).map (d α).toEmbedding = selected α i ∧
        blocks i ∩ (parts 1).map (d α).toEmbedding = blocks i \ selected α i) :=
    ⟨(hd α).1, (hd α).2.1⟩
  -- Construct the first-row count label locally. The scheduled length
  -- decomposition supplies its exact double-coset classification.
  have hrm : r ≤ m := by
    calc
      r = ∑ _i : Fin r, 1 := by simp
      _ ≤ m := Finset.sum_le_sum (fun i _ => hk i)
  have hfirst : parts 0 = Finset.univ.filter (fun x : Fin m => x.val < r) := by
    ext x
    by_cases hx : x.val < r <;> simp [parts, part, hx]
  have hcountprops (w : W) :
      (∀ i : Fin r, (blocks i ∩ (parts 0).map w.toEmbedding).card ≤ k i) ∧
      (∑ i : Fin r, (blocks i ∩ (parts 0).map w.toEmbedding).card) = r := by
    simpa only [hfirst] using closedMackey_count_properties k hrm w
  let label (w : W) : Counts :=
    ⟨fun i => (blocks i ∩ (parts 0).map w.toEmbedding).card,
      (hcountprops w).1, (hcountprops w).2⟩
  have hlabel (w : W) (α : Counts) :
      doubleCoset w = doubleCoset (d α) ↔ label w = α := by
    constructor
    · intro h
      apply Subtype.ext
      funext i
      exact ((hd α).2.2.1 w).mp h i
    · intro h
      apply ((hd α).2.2.1 w).mpr
      intro i
      exact congrArg (fun c : Counts => c.val i) h
  refine ⟨d, hsection, ?_⟩
  intro Γ X project partialNorm eCoupon
  -- Equation (7) supplies the typed cup, insertion, cap and outer actions.
  -- Keep their actual balanced quotient and the left regular extension.
  obtain ⟨left, right, hleft, hright, hcomm, _, cup, insert, cap, hcup, hinsert, hcap,
    hcupActions, hinsertActions, hcapActions, _⟩ := TypedHeckeCurlEvaluation R q N hr k hk hQP
  change ∀ h u v : H, left h (pure u v) = pure (h * u) v at hleft
  change ∀ u v : H, insert (pure u v) = pure (u * a) v at hinsert
  change ∀ u v : H, cap (pure u v) = u * v at hcap
  change ∀ h : H, cup h = left h omega at hcup
  have hstep (i : Fin (m - 1)) (hi : i ∈ JIndices) (w : W) :
      doubleCoset (w * cs.simple i) = doubleCoset w := by
    have hs : cs.simple i ∈ J := hJindices ▸ cs.simple_mem_parabolic hi
    exact DoubleCoset.mk_mul_mem ⟨_, hs⟩ w
  have hprojectBal (α : Counts) (u : H) (b : B) :
      project α (u * b.val) = project α u * b.val :=
    closedMackey_project_mul q JIndices doubleCoset (doubleCoset (d α)) hstep u b
  let leftB : Module B H := Module.compHom H (Subalgebra.val B).toRingHom
  let rightB : Module (MulOpposite B) H :=
    Module.compHom H (RingHom.op (Subalgebra.val B).toRingHom)
  -- The registered owner universal property applies to these restricted
  -- regular actions. The generator calculation above extends the reviewed
  -- q ≠ 1 summand stability to the all-q projector needed for descent.
  have hTensor := @BalancedTensorUniversalProperty.{_, _, _, _} B H H
    inferInstance inferInstance inferInstance rightB leftB
  have hpAdd (u u' v : H) : pure (u + u') v = pure u v + pure u' v :=
    hTensor.1.1 u u' v
  have hpZero (v : H) : pure 0 v = 0 := by
    have h := hpAdd 0 0 v
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero (pure 0 v)).trans h)).symm
  have hdescend (α : Counts) :
      ∃ f : AddMonoid.End Tensor, ∀ u v : H, f (pure u v) = pure (project α u) v := by
    refine ((hTensor.2 Tensor).1 ⟨fun p => pure (project α p.1) p.2, ?_, ?_, ?_⟩).exists
    · intro u u' v
      change pure (project α (u + u')) v = pure (project α u) v + pure (project α u') v
      rw [map_add, hpAdd]
    · intro u v v'
      exact hTensor.1.2.1 (project α u) v v'
    · intro b u v
      change pure (project α (u * b.val)) v = pure (project α u) (b.val * v)
      rw [hprojectBal]
      exact hTensor.1.2.2 b (project α u) v
  choose projectFirst hprojectFirst using hdescend
  have hprojectBasis (α : Counts) (w : W) :
      project α (Tw w) = if doubleCoset w = doubleCoset (d α) then Tw w else 0 := by
    simpa only [Tw, TauCeti.TypeAHeckeAlgebra.coe_basisTw] using
      (Module.Basis.constr_basis (TauCeti.TypeAHeckeAlgebra.basisTw q cs) R
        (fun w => if doubleCoset w = doubleCoset (d α) then Tw w else 0) w)

  let term (w : W) : H := e * Tw w * a * Tw w⁻¹ * e
  let component (α : Counts) := LinearMap.mulRight H (partialNorm α)
  -- The count labels partition DJ. Evaluate the sum of linear maps
  -- at an arbitrary input and reindex by the full finite label type.
  have htotal : LinearMap.mulRight H (e * Z * e) = ∑ α : Counts, component α := by
    have hcompressSum : e * Z * e = DJ.sum term := by
      change e * DJ.sum (fun w => Tw w * a * Tw w⁻¹) * e = DJ.sum term
      simp only [Finset.mul_sum, Finset.sum_mul, term, mul_assoc]
    have hfibers (α : Counts) :
        DJ.filter (fun w => doubleCoset w = doubleCoset (d α)) =
          DJ.filter (fun w => label w = α) :=
      Finset.filter_congr (fun w _ => hlabel w α)
    have hsum : (∑ α : Counts, partialNorm α) = DJ.sum term := by
      calc
        _ = ∑ α : Counts, (DJ.filter (fun w => label w = α)).sum term :=
          Finset.sum_congr rfl (fun α _ => congrArg (fun s : Finset W => s.sum term) (hfibers α))
        _ = _ := Finset.sum_fiberwise DJ label term
    apply LinearMap.ext
    intro h
    simp only [LinearMap.sum_apply, LinearMap.mulRight_apply, component]
    rw [hcompressSum, ← hsum, Finset.mul_sum]
  refine ⟨left, right, cup, projectFirst, insert, cap, component, hleft, hright, hcomm,
    hcup, hcupActions, hprojectFirst, hinsert, hcap, hinsertActions, hcapActions, ?_,
    fun _ => rfl, htotal, ?_⟩
  · intro α h
    have hcupOne : cup 1 = omega := by rw [hcup, map_one]; rfl
    -- Close the PBW projection of the finite cup at 1, with both e coupons
    -- on the regular boundary. The projection can be applied term by term
    -- before left multiplication by the input. The sandwich identity here
    -- is linear in the summands and uses only associativity with e.
    -- The symmetrizer identities enter through ExactParabolicCompression.
    change h * partialNorm α = cap (insert (left (h * e) (projectFirst α (cup 1)))) * e
    rw [hcupOne]
    change h * ((DJ.filter (fun w => doubleCoset w = doubleCoset (d α))).sum term) =
      cap (insert (left (h * e) (projectFirst α
        (DJ.sum (fun w => pure (Tw w) (Tw w⁻¹)))))) * e
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    rw [hprojectFirst, hprojectBasis]
    by_cases hw : doubleCoset w = doubleCoset (d α)
    · simp only [ite_eq_left hw, hleft, hinsert, hcap]
      simp only [term, mul_assoc]
    · simp only [ite_eq_right hw, hpZero]
      simp only [map_zero, mul_zero, zero_mul]
  · -- Crampé–Poulain d’Andecy, arXiv:2001.11372v1, proof of Proposition
    -- 9.5(1), calls an ideal generator a minimal central idempotent.
    -- At q = 1, 1 − s generates the sign ideal of ℂ[S₂] and squares to
    -- 2(1 − s). The compression here uses the manuscript’s actual scalar
    -- and inverse word unit, with no idempotency assumption on X.
    -- https://arxiv.org/abs/2001.11372v1
    -- Alphabeta Math's full quantum norm proof, steps 2–4. The registered
    -- compression computes the scalar after collision and inverse replacement.
    -- Identify its positive word unit using the common block-start shuffle.
    obtain ⟨g, hgfirst, hgafter, hglift, _⟩ :=
      FusedAntisymmetrizerIdentification R q N hr k hk hQP
    let first (i : Fin r) : Fin m := finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
    have hgFirst (x : Fin m) (hx : x.val < r) : g x = first ⟨x.val, hx⟩ := hgfirst x hx
    have hrm : r ≤ m := by
      calc
        r = ∑ _i : Fin r, 1 := by simp
        _ ≤ m := Finset.sum_le_sum (fun i _ => hk i)
    have hpart0 (x : Fin m) : x ∈ parts 0 ↔ x.val < r := by
      by_cases hx : x.val < r <;> simp [parts, part, hx]
    have hpart1 (x : Fin m) : x ∈ parts 1 ↔ r ≤ x.val := by
      by_cases hx : x.val < r <;> simp [parts, part, hx, Nat.le_of_not_lt]
    have hfirstCoord (i : Fin r) : blockCoordinates (first i) = ⟨i, ⟨0, hk i⟩⟩ :=
      Equiv.symm_apply_apply _ _
    have hgImage (y : Fin m) : (g.symm y).val < r ↔ (blockCoordinates y).2.val = 0 := by
      constructor
      · intro hy
        have h : y = first ⟨(g.symm y).val, hy⟩ :=
          (g.apply_symm_apply y).symm.trans (hgFirst _ hy)
        rw [h, hfirstCoord]
      · intro hy
        have hstart : first (block y) = y := by
          apply (finSigmaFinEquiv (n := k)).symm.injective
          change blockCoordinates (first (block y)) = blockCoordinates y
          rw [hfirstCoord]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hy.symm))
        let x : Fin m := ⟨(block y).val, lt_of_lt_of_le (block y).isLt hrm⟩
        have hx : x.val < r := (block y).isLt
        have hgx : g x = y := (hgFirst x hx).trans hstart
        rw [← hgx, g.symm_apply_apply]
        exact hx
    have hdImage (y : Fin m) :
        ((d transversal).symm y).val < r ↔ (blockCoordinates y).2.val = 0 := by
      rw [← hpart0, ← Finset.mem_map_equiv]
      have hcell := ((hsection transversal).2 (block y)).1
      have hy : y ∈ blocks (block y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hmem : y ∈ (parts 0).map (d transversal).toEmbedding ↔
          y ∈ selected transversal (block y) := by
        rw [← hcell, Finset.mem_inter]
        exact ⟨fun h => ⟨hy, h⟩, And.right⟩
      rw [hmem]
      change y ∈ (blocks (block y)).filter (fun x => (blockCoordinates x).2.val < 1) ↔ _
      rw [Finset.mem_filter, and_iff_right hy, Nat.lt_one_iff]
    have hgBefore : StrictMonoOn g {x : Fin m | x.val < r} := by
      intro x hx y hy hxy
      rw [hgFirst x hx, hgFirst y hy]
      exact TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff.mpr (Or.inl hxy)
    have hdBefore : StrictMonoOn (d transversal) {x : Fin m | x.val < r} :=
      fun x hx y hy hxy => (hsection transversal).1 0 ((hpart0 x).mpr hx) ((hpart0 y).mpr hy) hxy
    have hdAfter : StrictMonoOn (d transversal) {x : Fin m | r ≤ x.val} :=
      fun x hx y hy hxy => (hsection transversal).1 1 ((hpart1 x).mpr hx) ((hpart1 y).mpr hy) hxy
    have hgEq : g = d transversal := closedMackey_shuffle_eq hrm g (d transversal)
      hgBefore hdBefore hgafter hdAfter (fun y => (hgImage y).trans (hdImage y).symm)
    let word : List (Fin (m - 1)) :=
      List.flatMap (fun i : Fin r =>
        List.filter (fun j : Fin (m - 1) =>
          decide (i.val ≤ j.val ∧ j.val < Finset.sum (Finset.Iio i) k))
          (List.reverse (List.finRange (m - 1)))) (List.finRange r)
    let lift : Units H := (word.map (TauCeti.TypeAHeckeAlgebra.unitT q)).prod
    have hunit : Γ = lift := by
      apply Units.ext
      calc
        (Γ : H) = Tw (d transversal) := IsUnit.unit_spec _
        _ = Tw g := congrArg Tw hgEq.symm
        _ = (lift : H) := hglift
    have hcompress : e * Z * e = β • X := by
      change e * Z * e = β • (e * (Γ : H) * a * (↑(Γ⁻¹) : H) * e)
      rw [hunit]
      exact ExactParabolicCompression R q N hr k hk hQP
    rw [← htotal, hcompress]
    apply LinearMap.ext
    intro h
    simp only [LinearMap.mulRight_apply, LinearMap.smul_apply, mul_smul_comm]))
