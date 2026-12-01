import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.ParabolicHeckeSubalgebra
import FusedCentrality.BalancedTensorUniversalProperty

set_option maxHeartbeats 2000000

namespace FusedClassicalMackey

universe u v w

open MackeyDiagrams

private abbrev balance := fun {U V L : Type u} [Group U] [Group V] [Group L]
        (left : L →* U) (right : L →* V) =>
      show Setoid (U × V) from
        { r := fun x y => ∃ l : L, x.1 * left l⁻¹ = y.1 ∧ right l * x.2 = y.2
          iseqv := by
            constructor
            · intro x
              exact ⟨1, by simp, by simp⟩
            · rintro x y ⟨l, hl, hr⟩
              refine ⟨l⁻¹, ?_, ?_⟩
              · rw [← hl]
                simp [mul_assoc]
              · rw [← hr]
                simp [← mul_assoc]
            · rintro x y z ⟨l, hl, hr⟩ ⟨l', hl', hr'⟩
              refine ⟨l' * l, ?_, ?_⟩
              · rw [← hl', ← hl]
                simp [mul_assoc]
              · rw [← hr', ← hr]
                simp [mul_assoc] }

private def pairAct {U V L : Type u} [Group U] [Group V] [Group L]
    (left : L →* U) (right : L →* V) (u : U) (v : V) :
    Quotient (balance left right) → Quotient (balance left right) :=
  Quotient.map (fun x => (u * x.1, x.2 * v)) (by
    rintro x y ⟨l, hl, hr⟩
    refine ⟨l, ?_, ?_⟩
    · change (u * x.1) * left l⁻¹ = u * y.1
      rw [mul_assoc, hl]
    · change right l * (x.2 * v) = y.2 * v
      rw [← mul_assoc, hr])

private abbrev pairBiset {P J U V L : Type u} [Group P] [Group J] [Group U] [Group V]
    [Group L] (left : L →* U) (right : L →* V) (a : P →* U) (b : J →* V) :
    Biset P J where
  carrier := Quotient (balance left right)
  act := fun g => pairAct left right (a g.1) (b g.2⁻¹)
  one_act := by
    intro z
    induction z using Quotient.inductionOn with
    | h x =>
      change Quotient.mk (balance left right) (a 1 * x.1, x.2 * b (1⁻¹)) =
        Quotient.mk (balance left right) x
      rcases x with ⟨x, y⟩
      simp
  mul_act := by
    intro g h z
    induction z using Quotient.inductionOn with
    | h x =>
      change Quotient.mk (balance left right)
        (a (g.1 * h.1) * x.1, x.2 * b ((g.2 * h.2)⁻¹)) =
        Quotient.mk (balance left right)
          (a g.1 * (a h.1 * x.1), (x.2 * b h.2⁻¹) * b g.2⁻¹)
      simp [mul_assoc]

section Group

variable {G : Type u} [Group G]

private abbrev conjugate (J : Subgroup G) (d : G) :=
  Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J

private abbrev intersection (P J : Subgroup G) (d : G) := P ⊓ conjugate J d

private abbrev left (P J : Subgroup G) (d : G) : intersection P J d →* P :=
  Subgroup.inclusion inf_le_left

private abbrev right (P J : Subgroup G) (d : G) : intersection P J d →* J :=
  (MulEquiv.toMonoidHom (MulEquiv.symm (MulEquiv.subgroupMap (MulAut.conj d) J))).comp
    (Subgroup.inclusion inf_le_right)

private theorem coe_right (P J : Subgroup G) (d : G) (l : intersection P J d) :
    (right P J d l : G) = d⁻¹ * (l : G) * d := by
  exact MulAut.conj_symm_apply d l

private abbrev ambient (P J : Subgroup G) :=
  pairBiset (MonoidHom.id G) (MonoidHom.id G) P.subtype J.subtype

private abbrev piece (P J : Subgroup G) (d : G) :=
  pairBiset (left P J d) (right P J d) (MonoidHom.id P) (MonoidHom.id J)

/- Xiao's Mackey proof, step 1 (the balanced inclusion in §2.2, Theorem 2.2): use the multiplication model of the ambient balanced pairs. -/
private def ambientMultiply :
    Quotient (balance (MonoidHom.id G) (MonoidHom.id G)) → G :=
  Quotient.lift (fun x => x.1 * x.2) (by
    rintro x y ⟨l, hl, hr⟩
    change x.1 * l⁻¹ = y.1 at hl
    change l * x.2 = y.2 at hr
    rw [← hl, ← hr]
    group)

private theorem ambientMultiply_injective :
    Function.Injective (ambientMultiply (G := G)) := by
  have hreconstruct (z : Quotient (balance (MonoidHom.id G) (MonoidHom.id G))) :
      z = Quotient.mk _ (ambientMultiply z, 1) := by
    induction z using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      refine ⟨x.2⁻¹, ?_, ?_⟩
      · change x.1 * (x.2⁻¹)⁻¹ = x.1 * x.2
        rw [inv_inv]
      · exact inv_mul_cancel x.2
  intro x y h
  rw [hreconstruct x, hreconstruct y, h]

private def pieceMultiply (P J : Subgroup G) (d : G) : (piece P J d).carrier → G :=
  Quotient.lift (fun x : P × J => (x.1 : G) * d * (x.2 : G)) (by
    rintro x y ⟨l, hl, hr⟩
    rw [← hl, ← hr]
    change (x.1 : G) * d * (x.2 : G) =
      ((x.1 : G) * (l : G)⁻¹) * d * ((right P J d l : G) * (x.2 : G))
    rw [coe_right]
    group)

/- The unique surviving representative in Xiao's source proof (the lemma
   numbered 2.3) is implemented by injectivity of the
   quotient carrier inclusion. The connecting element witnesses balance. -/
private theorem pieceMultiply_injective (P J : Subgroup G) (d : G) :
    Function.Injective (pieceMultiply P J d) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      intro h
      change (x.1 : G) * d * (x.2 : G) = (y.1 : G) * d * (y.2 : G) at h
      let l₀ : P := y.1⁻¹ * x.1
      let j₀ : J := y.2 * x.2⁻¹
      have hconj : d * (j₀ : G) * d⁻¹ = (l₀ : G) := by
        change d * ((y.2 : G) * (x.2 : G)⁻¹) * d⁻¹ =
          (y.1 : G)⁻¹ * (x.1 : G)
        calc
          _ = (y.1 : G)⁻¹ * ((y.1 : G) * d * (y.2 : G)) * (x.2 : G)⁻¹ * d⁻¹ := by group
          _ = (y.1 : G)⁻¹ * ((x.1 : G) * d * (x.2 : G)) * (x.2 : G)⁻¹ * d⁻¹ := by rw [h]
          _ = _ := by group
      let l : intersection P J d :=
        ⟨(l₀ : G), l₀.prop, Subgroup.mem_map.mpr ⟨j₀, j₀.prop, hconj⟩⟩
      have hl : left P J d l = l₀ := rfl
      have hj : right P J d l = j₀ := by
        apply Subtype.ext
        rw [coe_right]
        change d⁻¹ * (l₀ : G) * d = _
        rw [← hconj]
        group
      apply Quotient.sound
      refine ⟨l, ?_, ?_⟩
      · change x.1 * left P J d l⁻¹ = y.1
        rw [map_inv, hl]
        dsimp [l₀]
        group
      · change right P J d l * x.2 = y.2
        rw [hj]
        dsimp [j₀]
        group

private def includePiece (P J : Subgroup G) (d : G) (x : (piece P J d).carrier) :
    (ambient P J).carrier :=
  Quotient.mk _ (pieceMultiply P J d x, 1)

private theorem includePiece_mk (P J : Subgroup G) (d : G) (p : P) (j : J) :
    includePiece P J d (Quotient.mk (balance (left P J d) (right P J d)) (p, j)) =
      Quotient.mk (balance (MonoidHom.id G) (MonoidHom.id G)) ((p : G) * d, (j : G)) := by
  apply ambientMultiply_injective
  change (p : G) * d * (j : G) * 1 = (p : G) * d * (j : G)
  rw [mul_one]

private theorem includePiece_equivariant (P J : Subgroup G) (d : G) (g : P × J)
    (x : (piece P J d).carrier) :
    includePiece P J d ((piece P J d).act g x) =
      (ambient P J).act g (includePiece P J d x) := by
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨p, j⟩
    change includePiece P J d (Quotient.mk _ (g.1 * p, j * g.2⁻¹)) =
      (ambient P J).act g (includePiece P J d (Quotient.mk _ (p, j)))
    rw [includePiece_mk, includePiece_mk]
    change Quotient.mk (balance (MonoidHom.id G) (MonoidHom.id G))
      (((g.1 : G) * (p : G)) * d, (j : G) * ((g.2 : G)⁻¹)) =
      Quotient.mk (balance (MonoidHom.id G) (MonoidHom.id G))
        ((g.1 : G) * ((p : G) * d), (j : G) * ((g.2 : G)⁻¹))
    rw [mul_assoc]

private theorem includePiece_injective (P J : Subgroup G) (d : G) :
    Function.Injective (includePiece P J d) := by
  intro x y h
  apply pieceMultiply_injective P J d
  have hmul := congrArg ambientMultiply h
  change pieceMultiply P J d x * 1 = pieceMultiply P J d y * 1 at hmul
  simpa only [mul_one] using hmul

private theorem in_range_iff (P J : Subgroup G) (d : G) (y : (ambient P J).carrier) :
    y ∈ Set.range (includePiece P J d) ↔
      DoubleCoset.mk P J d = DoubleCoset.mk P J (ambientMultiply y) := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h x =>
      exact ⟨x.1, x.1.prop, x.2, x.2.prop, mul_one _⟩
  · rintro ⟨p, hp, j, hj, hy⟩
    refine ⟨Quotient.mk _ (⟨p, hp⟩, ⟨j, hj⟩), ambientMultiply_injective ?_⟩
    change p * d * j * 1 = ambientMultiply y
    rw [mul_one, hy]

end Group

section Linearization

open MackeyDiagrams.Biset MackeyDiagrams.Biset.Hom

/- Xiao, §2.2, steps 2–3, equations (2.5)–(2.6): the projections keep the unique preimage within
   each carrier range, and the orthogonality identities give the direct sum.
   The native owner lemmas work over an arbitrary commutative semiring. The
   assembled complex representation theorem has a different carrier, so we
   apply those lemmas to the equivariant balanced-pair inclusions themselves. -/
private theorem linearize {P J : Type u} [Group P] [Group J] (R : Type v) [CommSemiring R]
    {I : Type w} [DecidableEq I] (X : I → Biset P J) (Y : Biset P J)
    (f : ∀ i, (X i).carrier → Y.carrier)
    (equivariant : ∀ i g z, f i ((X i).act g z) = Y.act g (f i z))
    (injective : ∀ i, Function.Injective (f i))
    (partition : ∀ y, ∃! i, y ∈ Set.range (f i)) :
    ∃ e : (Π₀ i, Finsupp (X i).carrier R) ≃ₗ[R] Finsupp Y.carrier R,
      (∀ g x, e (DFinsupp.mapRange.linearMap (fun i => (X i).actLinear R g) x) =
        Y.actLinear R g (e x)) ∧
      ∀ i z c, e (DFinsupp.single i (Finsupp.single z c)) = Finsupp.single (f i z) c := by
  classical
  have finite (i : I) (y : Y.carrier) : Set.Finite {z | f i z = y} :=
    Set.Subsingleton.finite (fun _ hx _ hz => injective i (hx.trans hz.symm))
  let incl (i : I) : Hom R (X i) Y := ofFunction (f i) (equivariant i)
  let proj (i : I) : Hom R Y (X i) := transfer R (f i) (equivariant i) (finite i)
  let term (x : Finsupp Y.carrier R) (i : I) :=
    (incl i).toLinearMap ((proj i).toLinearMap x)
  have sumExists (x : Finsupp Y.carrier R) :
      ∃ h : Set.Finite (Function.support (term x)), x = ∑ i ∈ h.toFinset, term x i :=
    sum_partition_projections X f equivariant finite injective partition x
  have sumFinite (x : Finsupp Y.carrier R) : Set.Finite (Function.support (term x)) :=
    (sumExists x).choose
  have sumIdentity (x : Finsupp Y.carrier R) :
      x = ∑ i ∈ (sumFinite x).toFinset, term x i := (sumExists x).choose_spec
  have diagonal (i : I) (x : Finsupp (X i).carrier R) :
      (proj i).toLinearMap ((incl i).toLinearMap x) = x := by
    exact congrArg (fun h : Hom R (X i) (X i) => h.toLinearMap x)
      (inclusion_projection (f i) (equivariant i) (finite i) (injective i))
  have offDiagonal (i j : I) (hne : i ≠ j) (x : Finsupp (X i).carrier R) :
      (proj j).toLinearMap ((incl i).toLinearMap x) = 0 := by
    have disjoint : Disjoint (Set.range (f j)) (Set.range (f i)) := by
      apply Set.disjoint_left.mpr
      intro y hj hi
      obtain ⟨k, _, unique⟩ := partition y
      exact hne ((unique i hi).trans (unique j hj).symm)
    exact congrArg (fun h : Hom R (X i) (X j) => h.toLinearMap x)
      (projection_between_disjoint (f j) (equivariant j) (finite j)
        (f i) (equivariant i) disjoint)
  let split := orthogonalDirectSum (fun i => (incl i).toLinearMap)
    (fun i => (proj i).toLinearMap) sumFinite sumIdentity diagonal offDiagonal
  have coordinate (y : Finsupp Y.carrier R) (i : I) :
      split y i = (proj i).toLinearMap y :=
    orthogonalDirectSum_apply _ _ sumFinite sumIdentity diagonal offDiagonal y i
  let V := Π₀ i, Finsupp (X i).carrier R
  have inverseCoordinate (x : V) (i : I) :
      (proj i).toLinearMap (split.symm x) = x i := by
    rw [← coordinate, LinearEquiv.apply_symm_apply]
  refine ⟨split.symm, ?_, ?_⟩
  · intro g x
    apply split.injective
    rw [LinearEquiv.apply_symm_apply]
    apply DFinsupp.ext
    intro i
    change (X i).actLinear R g (x i) = split (Y.actLinear R g (split.symm x)) i
    rw [coordinate, (proj i).commutes, inverseCoordinate]
  · intro i z c
    apply split.injective
    rw [LinearEquiv.apply_symm_apply]
    have hinc := ofFunction_single (R := R) (f i) (equivariant i) z c
    rw [← hinc]
    apply DFinsupp.ext
    intro j
    change (DFinsupp.single i (Finsupp.single z c) : V) j =
      split ((incl i).toLinearMap (Finsupp.single z c)) j
    rw [coordinate]
    by_cases h : j = i
    · subst j
      rw [DFinsupp.single_eq_same, diagonal]
    · rw [DFinsupp.single_eq_of_ne h, offDiagonal i j (Ne.symm h)]

end Linearization

private theorem decompose {G : Type u} [Group G] {I : Type w}
    [DecidableEq I] (R : Type v) [CommSemiring R] (P J : Subgroup G)
    (classify : DoubleCoset.Quotient (P : Set G) (J : Set G) ≃ I)
    (d : I → G) (hd : ∀ i, DoubleCoset.mk P J (d i) = classify.symm i) :
    ∃ e : (Π₀ i, Finsupp (Quotient (balance (left P J (d i)) (right P J (d i)))) R) ≃ₗ[R]
        Finsupp (Quotient (balance (MonoidHom.id G) (MonoidHom.id G))) R,
      (∀ (p : P) (j : J) x,
        e (DFinsupp.mapRange.linearMap
            (fun i => Finsupp.lmapDomain R R (pairAct (left P J (d i)) (right P J (d i)) p j)) x) =
          Finsupp.lmapDomain R R (pairAct (MonoidHom.id G) (MonoidHom.id G) (p : G) (j : G)) (e x)) ∧
      ∀ (i : I) (p : P) (j : J),
        e (DFinsupp.single i (Finsupp.single (Quotient.mk _ (p, j)) (1 : R))) =
          Finsupp.single (Quotient.mk _ ((p : G) * d i, (j : G))) 1 := by
  have partition (y : (ambient P J).carrier) : ∃! i, y ∈ Set.range (includePiece P J (d i)) := by
    let i := classify (DoubleCoset.mk P J (ambientMultiply y))
    refine ⟨i, (in_range_iff P J (d i) y).mpr ?_, ?_⟩
    · rw [hd, classify.symm_apply_apply]
    · intro j hj
      have h := (in_range_iff P J (d j) y).mp hj
      rw [hd, Equiv.symm_apply_eq] at h
      exact h
  obtain ⟨e, equivariant, basis⟩ := linearize R (fun i => piece P J (d i)) (ambient P J)
    (fun i => includePiece P J (d i)) (fun i => includePiece_equivariant P J (d i))
    (fun i => includePiece_injective P J (d i)) partition
  refine ⟨e, ?_, ?_⟩
  · intro p j x
    have h := equivariant (p, j⁻¹) x
    change e (DFinsupp.mapRange.linearMap (fun i =>
      Finsupp.lmapDomain R R (pairAct (left P J (d i)) (right P J (d i)) p (j⁻¹)⁻¹)) x) =
        Finsupp.lmapDomain R R
          (pairAct (MonoidHom.id G) (MonoidHom.id G) (p : G) (((j⁻¹)⁻¹ : J) : G)) (e x) at h
    simpa only [inv_inv] using h
  · intro i p j
    rw [basis, includePiece_mk]

end FusedClassicalMackey

theorem ClassicalParabolicMackeyDecomposition : (
∀ (R : Type*) [CommRing R] (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i)
    (_ : IsUnit (Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : R)))),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    let selected := fun (α : Counts) (i : Fin r) =>
      Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
    let balance := fun {U V L : Type} [Group U] [Group V] [Group L]
        (left : L →* U) (right : L →* V) =>
      show Setoid (U × V) from
        { r := fun x y => ∃ l : L, x.1 * left l⁻¹ = y.1 ∧ right l * x.2 = y.2
          iseqv := by
            constructor
            · intro x
              exact ⟨1, by simp, by simp⟩
            · rintro x y ⟨l, hl, hr⟩
              refine ⟨l⁻¹, ?_, ?_⟩
              · rw [← hl]
                simp [mul_assoc]
              · rw [← hr]
                simp [← mul_assoc]
            · rintro x y z ⟨l, hl, hr⟩ ⟨l', hl', hr'⟩
              refine ⟨l' * l, ?_, ?_⟩
              · rw [← hl', ← hl]
                simp [mul_assoc]
              · rw [← hr', ← hr]
                simp [mul_assoc] }
    let boundary := fun {U V L : Type} [Group U] [Group V] [Group L]
        (left : L →* U) (right : L →* V) (u : U) (v : V) =>
      Finsupp.lmapDomain R R
        (Quotient.map (sa := balance left right) (sb := balance left right)
          (fun x => (u * x.1, x.2 * v))
          (by
            rintro x y ⟨l, hl, hr⟩
            refine ⟨l, ?_, ?_⟩
            · change (u * x.1) * left l⁻¹ = u * y.1
              rw [mul_assoc, hl]
            · change right l * (x.2 * v) = y.2 * v
              rw [← mul_assoc, hr]))
    ∃ d : Counts → W,
      (∀ α : Counts,
        (∀ j : Fin 2, StrictMonoOn (d α) (A j : Set (Fin m))) ∧
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding (d α)) (A 0) = selected α i ∧
          B i ∩ Finset.map (Equiv.toEmbedding (d α)) (A 1) = B i \ selected α i)) ∧
      let conjugateJ := fun α : Counts =>
        Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj (d α))) J
      let K := fun α : Counts => P ⊓ conjugateJ α
      let left := fun α : Counts => Subgroup.inclusion (show K α ≤ P from inf_le_left)
      let right := fun α : Counts =>
        MonoidHom.comp
          (MulEquiv.toMonoidHom (MulEquiv.symm
            (MulEquiv.subgroupMap (MulAut.conj (d α)) J)))
          (Subgroup.inclusion (show K α ≤ conjugateJ α from inf_le_right))
      let ambientBalance := balance (MonoidHom.id W) (MonoidHom.id W)
      let summandBalance := fun α : Counts => balance (left α) (right α)
      let whole := Finsupp (Quotient ambientBalance) R
      let summand := fun α : Counts => Finsupp (Quotient (summandBalance α)) R
      letI : DecidableEq Counts := Classical.decEq Counts
      ∃ e : LinearEquiv (RingHom.id R) (DFinsupp summand) whole,
        (∀ (p : P) (j : J) (x : DFinsupp summand),
          e (DFinsupp.mapRange.linearMap
              (fun α => boundary (left α) (right α) p j) x) =
            boundary (MonoidHom.id W) (MonoidHom.id W) (p : W) (j : W) (e x)) ∧
        (∀ (α : Counts) (p : P) (j : J),
          e (DFinsupp.single α
              (Finsupp.single (Quotient.mk (summandBalance α) (p, j)) (1 : R))) =
            Finsupp.single
              (Quotient.mk ambientBalance ((p : W) * d α, (j : W))) (1 : R))
) :=
(by
  classical
  intro R _ N r hr k hk _hUnit m W blockCoordinates block part B A P J Counts selected balance boundary
  obtain ⟨classify, _, representatives⟩ := ParabolicDoubleCosetMatrices N hr k hk
  -- Section 2, Eq. (8), and §4: the registered classification supplies the
  -- count vectors and the prescribed ordered representatives, including empty cells.
  let d : Counts → W := fun α => (representatives α).choose
  have hd (α : Counts) : DoubleCoset.mk P J (d α) = classify.symm α :=
    (representatives α).choose_spec.1
  refine ⟨d, ?_, ?_⟩
  · intro α
    exact ⟨(representatives α).choose_spec.2.1, (representatives α).choose_spec.2.2.1⟩
  -- At q = 1 the theorem uses the free modules on balanced pairs. Neither
  -- norm centrality nor an inverse to the block factorial product is needed
  -- for this change of basis. The outward J action is restored from the
  -- owner's convention (p,j) ↦ p • x • j⁻¹ by passing (p,j⁻¹).
  exact @FusedClassicalMackey.decompose W _ Counts (Classical.decEq Counts) R _ P J classify d hd)

#print axioms ClassicalParabolicMackeyDecomposition
