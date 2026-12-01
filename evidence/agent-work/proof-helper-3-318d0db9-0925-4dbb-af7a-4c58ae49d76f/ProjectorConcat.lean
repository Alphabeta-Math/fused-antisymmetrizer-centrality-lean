import Batteries.Tactic.OpenPrivate
import FusedCentrality.HeckeCanonicalTraceDuality
import Mathlib.Algebra.BigOperators.Fin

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

theorem projector_as_reviewed {K : Type} [Field K] (q : Kˣ) {s : ℕ}
    (k : Fin s → ℕ) (hu : IsUnit (normalizer q k)) :
    (↑((IsUnit.unit hu)⁻¹) : K) • weighted q (colour k) = projector q k := by
  simp only [Units.val_inv_eq_inv_val, IsUnit.unit_spec, projector]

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

theorem projector_one_more {K : Type} [Field K] (q : Kˣ)
    {r : ℕ} (k : Fin (r+1) → ℕ)
    (h : strands (initialBlocks k) + strands (fun _ : Fin 1 => k (Fin.last r)) = strands k) :
    AlgEquiv.cast (R := K) (A := H q) h
      (castAdd K q _ _ (projector q (initialBlocks k)) *
        natAdd K q _ _ (projector q (fun _ : Fin 1 => k (Fin.last r)))) = projector q k := by
  have hs : suffix (d := 1) k = (fun _ : Fin 1 => k (Fin.last r)) := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  have aux (u : Fin 1 → ℕ) (hu : suffix k = u)
      (h : strands (initialBlocks k) + strands u = strands k) :
      AlgEquiv.cast (R := K) (A := H q) h
        (castAdd K q _ _ (projector q (initialBlocks k)) *
          natAdd K q _ _ (projector q u)) = projector q k := by
    subst u
    exact projector_split_sum q k h
  exact aux _ hs h

theorem projector_empty {K : Type} [Field K] (q : Kˣ) (k : Fin 0 → ℕ) :
    projector q k = 1 := by
  have h : strands k = 0 := Fintype.sum_empty _
  let S := Blocks k
  let : Fintype S := Fintype.ofFinite S
  have hone (p : S) : p = 1 := by
    apply Subtype.ext
    ext x
    exact Fin.elim0 (Fin.cast h x)
  simp only [projector, normalizer, Fintype.prod_empty, inv_one, one_smul, weighted]
  change (∑ p : S, (q : K) ^ (permCoxeterSystem _).length p.val •
    Tw q (permCoxeterSystem _) p.val) = 1
  rw [Fintype.sum_eq_single (1 : S)]
  · simp [CoxeterSystem.length_one, Tw_one]
  · intro p hp
    exact (hp (hone p)).elim

def fullWeighted {K : Type} [Field K] (q : Kˣ) (a : ℕ) : H q a :=
  ∑ w : Equiv.Perm (Fin a),
    (q : K) ^ (permCoxeterSystem a).length w • Tw q (permCoxeterSystem a) w

private theorem weighted_of_subsingleton {K : Type} [Field K] (q : Kˣ)
    {a : ℕ} {C : Type} [Subsingleton C] (col : Fin a → C) :
    weighted q col = fullWeighted q a := by
  let S := fiberSubgroup col
  let : Fintype S := Fintype.ofFinite S
  let E : Equiv.Perm (Fin a) ≃ S :=
    { toFun := fun w => ⟨w, mem_fiberSubgroup.mpr (fun _ => Subsingleton.elim _ _)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact (E.sum_comp (fun p : S =>
    (q : K) ^ (permCoxeterSystem a).length p.val • Tw q (permCoxeterSystem a) p.val)).symm

theorem projector_singleton {K : Type} [Field K] (q : Kˣ) (t : ℕ)
    (h : strands (fun _ : Fin 1 => t) = t) :
    AlgEquiv.cast (R := K) (A := H q) h (projector q (fun _ : Fin 1 => t)) =
      (∏ j ∈ Finset.range t, ∑ v ∈ Finset.range (j + 1), ((q : K) ^ 2) ^ v)⁻¹ •
        fullWeighted q t := by
  have hcast {a b : ℕ} (h : a = b) :
      AlgEquiv.cast (R := K) (A := H q) h (fullWeighted q a) = fullWeighted q b := by
    subst b
    rfl
  simp only [projector, map_smul, normalizer, Fin.prod_univ_one, weighted_of_subsingleton, hcast]

def place {K : Type} [Field K] (q : Kˣ) (a b : ℕ) (x : H q a) (y : H q b) :
    H q (a+b) :=
  castAdd K q a b x * natAdd K q a b y

theorem stage_block_eq {K : Type} [Field K] (q : Kˣ) (a b : ℕ) (x : H q a) (y : H q b) :
    (stageEquiv K q (a + b)).symm
      (InfiniteTypeAHeckeAlgebra.blockIncl K q a b
        (TensorProduct.tmul K (stageEquiv K q a x) (stageEquiv K q b y))) =
      place q a b x y := by
  apply toInfinite_injective K q (a + b)
  rw [place, toInfinite_stageEquiv_symm_apply, InfiniteTypeAHeckeAlgebra.coe_blockIncl_tmul,
    map_mul, toInfinite_castAdd, toInfinite_natAdd]
  rfl

theorem place_assoc {K : Type} [Field K] (q : Kˣ) (a b c : ℕ)
    (x : H q a) (y : H q b) (z : H q c) :
    AlgEquiv.cast (R := K) (A := H q) (Nat.add_assoc a b c)
      (place q (a+b) c (place q a b x y) z) =
    place q a (b+c) x (place q b c y z) := by
  have hcast {m n : ℕ} (h : m = n) (u : H q m) :
      toInfinite K q n (AlgEquiv.cast (R := K) (A := H q) h u) = toInfinite K q m u := by
    subst n
    rfl
  apply toInfinite_injective K q (a+(b+c))
  simp only [hcast, place, map_mul, toInfinite_castAdd, toInfinite_natAdd,
    InfiniteTypeAHeckeAlgebra.shift_shift, mul_assoc]

theorem place_cast_right {K : Type} [Field K] (q : Kˣ) (a : ℕ)
    {b c : ℕ} (h : b = c) (x : H q a) (y : H q b) :
    AlgEquiv.cast (R := K) (A := H q) (congrArg (a + ·) h) (place q a b x y) =
      place q a c x (AlgEquiv.cast (R := K) (A := H q) h y) := by
  subst c
  rfl

theorem place_empty {K : Type} [Field K] (q : Kˣ) (a : ℕ)
    (x : H q a) (k : Fin 0 → ℕ) (h : a + strands k = a) :
    AlgEquiv.cast (R := K) (A := H q) h
      (place q a (strands k) x (projector q k)) = x := by
  have hz : strands k = 0 := Fintype.sum_empty _
  rw [projector_empty]
  have aux (b : ℕ) (hb : b = 0) (hh : a+b = a) :
      AlgEquiv.cast (R := K) (A := H q) hh (place q a b x 1) = x := by
    subst b
    apply toInfinite_injective K q a
    change toInfinite K q (a+0) (place q a 0 x 1) = _
    rw [place, map_one, mul_one, toInfinite_castAdd]
  exact aux _ hz h

theorem cast_trans_apply {K : Type} [Field K] (q : Kˣ)
    {u v w : ℕ} (h₁ : u = v) (h₂ : v = w) (z : H q u) :
    AlgEquiv.cast (R := K) (A := H q) (h₁.trans h₂) z =
      AlgEquiv.cast (R := K) (A := H q) h₂ (AlgEquiv.cast (R := K) (A := H q) h₁ z) := by
  subst v
  subst w
  rfl

theorem place_projector_split {K : Type} [Field K] (q : Kˣ) (a : ℕ) (x : H q a)
    {r d n : ℕ} (split : r+d = n) (k : Fin n → ℕ)
    (h : strands (initialBlocks (reviewedBlocks split k)) +
      strands (suffix (reviewedBlocks split k)) = strands k) :
    let l := initialBlocks (reviewedBlocks split k)
    let r' := suffix (reviewedBlocks split k)
    let b := strands l
    let c := strands r'
    AlgEquiv.cast (R := K) (A := H q) ((Nat.add_assoc a b c).trans (congrArg (a + ·) h))
      (place q (a+b) c (place q a b x (projector q l)) (projector q r')) =
    place q a (strands k) x (projector q k) := by
  intro l r' b c
  rw [cast_trans_apply q (Nat.add_assoc a b c) (congrArg (a + ·) h),
    place_assoc, place_cast_right q a h]
  exact congrArg (place q a (strands k) x) (projector_split q split k h)


theorem place_cast_left {K : Type} [Field K] (q : Kˣ) {a b : ℕ} (c : ℕ)
    (h : a = b) (x : H q a) (y : H q c) :
    AlgEquiv.cast (R := K) (A := H q) (congrArg (· + c) h) (place q a c x y) =
      place q b c (AlgEquiv.cast (R := K) (A := H q) h x) y := by
  subst b
  rfl

theorem place_projector_split_cast {K : Type} [Field K] (q : Kˣ) (a : ℕ) (x : H q a)
    {r d n m : ℕ} (split : r+d = n) (k : Fin n → ℕ)
    (h : strands (initialBlocks (reviewedBlocks split k)) +
      strands (suffix (reviewedBlocks split k)) = strands k)
    (h₁ : a + strands (initialBlocks (reviewedBlocks split k)) = m)
    (h₂ : m + strands (suffix (reviewedBlocks split k)) = a + strands k) :
    let l := initialBlocks (reviewedBlocks split k)
    let r' := suffix (reviewedBlocks split k)
    let b := strands l
    let c := strands r'
    AlgEquiv.cast (R := K) (A := H q) h₂
      (place q m c (AlgEquiv.cast (R := K) (A := H q) h₁
        (place q a b x (projector q l))) (projector q r')) =
    place q a (strands k) x (projector q k) := by
  intro l r' b c
  rw [← place_cast_left q c h₁, ← cast_trans_apply q (congrArg (· + c) h₁) h₂]
  exact place_projector_split q a x split k h

theorem projector_one_more_strands {K : Type} [Field K] (q : Kˣ)
    {r : ℕ} (k : Fin (r+1) → ℕ)
    (h : strands (initialBlocks k) + k (Fin.last r) = strands k) :
    let t := k (Fin.last r)
    AlgEquiv.cast (R := K) (A := H q) h
      (place q (strands (initialBlocks k)) t (projector q (initialBlocks k))
        ((∏ j ∈ Finset.range t, ∑ v ∈ Finset.range (j + 1), ((q : K) ^ 2) ^ v)⁻¹ •
          fullWeighted q t)) = projector q k := by
  intro t
  let a := strands (initialBlocks k)
  let b := strands (fun _ : Fin 1 => t)
  have hb : b = t := Fin.sum_univ_one _
  rw [← projector_singleton q t hb, ← place_cast_right q a hb,
    ← cast_trans_apply q (congrArg (a + ·) hb) h]
  exact projector_one_more q k ((congrArg (a + ·) hb).trans h)

theorem place_empty_split {K : Type} [Field K] (q : Kˣ) {n : ℕ}
    (k : Fin n → ℕ) (x : H q (strands k))
    (h : strands (initialBlocks (d := 0) k) + strands (suffix (d := 0) k) = strands k) :
    AlgEquiv.cast (R := K) (A := H q) h
      (place q (strands (initialBlocks (d := 0) k)) (strands (suffix (d := 0) k))
        x (projector q (suffix (d := 0) k))) = x :=
  place_empty q (strands k) x (suffix (d := 0) k) h

-- Use the reviewed bindings literally to check their connection to the local helpers.
theorem reviewed_projector_split {K : Type} [Field K] (q : Kˣ)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0)
    (r d n : ℕ) (split : r + d = n) (k : Fin n → ℕ) :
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
  let blockInclusion := fun (a b : Nat) (x : H a) (y : H b) =>
    (TauCeti.TypeAHeckeAlgebra.stageEquiv K q (a + b)).symm
      (TauCeti.InfiniteTypeAHeckeAlgebra.blockIncl K q a b
        (TensorProduct.tmul K
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q a x)
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q b y)))
  let blocks := fun i : Fin (r + d) => k (Fin.cast split i)
  let initialBlocks := fun i : Fin r => blocks (Fin.castAdd d i)
  let suffix := fun i : Fin d => blocks (Fin.natAdd r i)
  let strandSplit : m initialBlocks + m suffix = m k := by
    have hcount := Fin.sum_univ_add blocks
    have hcast := Fintype.sum_equiv (Fin.castOrderIso split).toEquiv blocks k (fun _ => rfl)
    exact Eq.trans hcount.symm hcast
  e k = AlgEquiv.cast (R := K) (A := H) strandSplit
    (castAdd K q (m initialBlocks) (m suffix) (e initialBlocks) *
      natAdd K q (m initialBlocks) (m suffix) (e suffix)) ∧
  e k = AlgEquiv.cast (R := K) (A := H) strandSplit
    (blockInclusion (m initialBlocks) (m suffix) (e initialBlocks) (e suffix)) := by
  intro H m qInteger QP quantumUnit e blockInclusion blocks initialBlocks suffix strandSplit
  have he {s : ℕ} (u : Fin s → ℕ) : e u = projector q u :=
    projector_as_reviewed q u (quantumUnit s u)
  have hplace : e k = AlgEquiv.cast (R := K) (A := H) strandSplit
      (place q (m initialBlocks) (m suffix) (e initialBlocks) (e suffix)) := by
    rw [he k, he initialBlocks, he suffix]
    exact (projector_split q split k strandSplit).symm
  refine ⟨hplace, ?_⟩
  change e k = AlgEquiv.cast (R := K) (A := H) strandSplit
    ((stageEquiv K q (m initialBlocks + m suffix)).symm
      (InfiniteTypeAHeckeAlgebra.blockIncl K q (m initialBlocks) (m suffix)
        (TensorProduct.tmul K (stageEquiv K q (m initialBlocks) (e initialBlocks))
          (stageEquiv K q (m suffix) (e suffix)))))
  rw [stage_block_eq]
  exact hplace

end FullKernelProjector

#print axioms FullKernelProjector.reviewed_projector_split
#print axioms FullKernelProjector.projector_one_more
#print axioms FullKernelProjector.projector_empty
#print axioms FullKernelProjector.place_empty
#print axioms FullKernelProjector.place_projector_split
#print axioms FullKernelProjector.place_cast_left
#print axioms FullKernelProjector.projector_singleton
#print axioms FullKernelProjector.projector_one_more_strands
#print axioms FullKernelProjector.place_empty_split
#print axioms FullKernelProjector.place_projector_split_cast
