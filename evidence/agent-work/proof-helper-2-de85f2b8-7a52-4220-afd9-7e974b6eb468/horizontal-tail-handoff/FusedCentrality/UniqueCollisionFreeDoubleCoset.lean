import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.ParabolicLengthAdditiveDecomposition

set_option maxHeartbeats 2000000

theorem UniqueCollisionFreeDoubleCoset : (
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
    let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
      DoubleCoset.mk P J
    let firstRow := fun (w : W) (i : Fin r) =>
      Finset.card (B i ∩ Finset.map (Equiv.toEmbedding w) (A 0))
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    (∀ α : Counts, (∀ i : Fin r, α.val i ≤ 1) ↔ (∀ i : Fin r, α.val i = 1)) ∧
    ∃ gamma : W,
      (∀ (x : Fin m) (hx : x.val < r),
        gamma x = finSigmaFinEquiv (n := k) ⟨⟨x.val, hx⟩, ⟨0, hk ⟨x.val, hx⟩⟩⟩) ∧
      (∀ j : Fin 2, StrictMonoOn gamma (A j : Set (Fin m))) ∧
      (∀ w : W, doubleCoset w = doubleCoset gamma ↔ ∀ i : Fin r, firstRow w i ≤ 1) ∧
      (∀ w : W, doubleCoset w = doubleCoset gamma →
        length gamma ≤ length w ∧ (length w = length gamma → w = gamma))
) :=
(by
  classical
  intro N r hr k hk m W coords block part B A P J length doubleCoset firstRow Counts
  -- Alphabeta Math, “Full quantum relative-norm proof,” step 2 (article §4,
  -- after Lemma 4.1). The row sum in (8) saturates the componentwise bound.
  have allOnes (a : Counts) (ha : ∀ i, a.val i ≤ 1) : ∀ i, a.val i = 1 := by
    have hsum : Finset.sum Finset.univ a.val = Finset.sum Finset.univ (fun _ : Fin r => 1) :=
      a.property.2.trans (by simp)
    intro i
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => ha j)).mp hsum i (Finset.mem_univ i)
  refine ⟨fun a => ⟨allOnes a, fun ha i => (ha i).le⟩, ?_⟩
  let ones : Counts := ⟨fun _ => 1, ⟨fun i => hk i, by simp⟩⟩
  -- The registered matrix theorem supplies the ordered representative and
  -- its unique minimum property. These clauses already include the length
  -- conclusion, so the separate length-additive factorization is unnecessary.
  obtain ⟨classify, hclassify, hrep⟩ := ParabolicDoubleCosetMatrices N hr k hk
  obtain ⟨gamma, hgamma, hmono, hcells, hmin, _⟩ := hrep ones
  refine ⟨gamma, ?_, hmono, ?_, hmin⟩
  · have hrm : r ≤ m := calc
      r = Finset.sum Finset.univ (fun _ : Fin r => 1) := by simp
      _ ≤ Finset.sum Finset.univ k := Finset.sum_le_sum (fun i _ => hk i)
      _ = m := rfl
    let embed : Fin r → Fin m := fun i => ⟨i.val, i.isLt.trans_le hrm⟩
    let start : Fin r → Fin m :=
      fun i => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
    -- Xiao §7.2, step 1: the first cell of each target block is its
    -- singleton start. Prefix offsets order these starts by block index.
    have startMono : StrictMono start := by
      intro i j hij
      exact TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff.mpr (Or.inl hij)
    let targets := Finset.univ.map (⟨start, startMono.injective⟩ : Fin r ↪ Fin m)
    have hcard : targets.card = r := by simp [targets]
    have embed_mem (i : Fin r) : embed i ∈ A 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact ite_eq_left i.isLt
    have mapped_mem (i : Fin r) : gamma (embed i) ∈ targets := by
      let y := gamma (embed i)
      have hy : y ∈ B (block y) ∩ Finset.map (Equiv.toEmbedding gamma) (A 0) :=
        Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            Finset.mem_map.mpr ⟨embed i, embed_mem i, rfl⟩⟩
      rw [(hcells (block y)).1] at hy
      have hoff : (coords y).2.val < 1 := (Finset.mem_filter.mp hy).2
      have hzero : (coords y).2.val = 0 := Nat.lt_one_iff.mp hoff
      have hstart : start (block y) = y := by
        apply coords.injective
        change (finSigmaFinEquiv (n := k)).symm
          (finSigmaFinEquiv (n := k) ⟨block y, ⟨0, hk (block y)⟩⟩) = coords y
        rw [Equiv.symm_apply_apply]
        exact congrArg (Sigma.mk (block y)) (Fin.ext hzero.symm)
      exact Finset.mem_map.mpr ⟨block y, Finset.mem_univ _, hstart⟩
    -- Xiao §7.2, step 2: identify the ordered matching by uniqueness of
    -- increasing enumeration. This also allows an empty second part.
    have mappedMono : StrictMono (fun i => gamma (embed i)) :=
      fun i j hij => hmono 0 (embed_mem i) (embed_mem j) hij
    have hordered : (fun i => gamma (embed i)) = start :=
      (Finset.orderEmbOfFin_unique hcard mapped_mem mappedMono).trans
        (Finset.orderEmbOfFin_unique hcard
          (fun i => Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩) startMono).symm
    intro x hx
    exact congrFun hordered ⟨x.val, hx⟩
  · have hgammaClass : classify (doubleCoset gamma) = ones := by
      change classify (DoubleCoset.mk P J gamma) = ones
      rw [hgamma, Equiv.apply_symm_apply]
    have hrow (w : W) (i : Fin r) : (classify (doubleCoset w)).val i = firstRow w i := by
      have h := hclassify w 0 i
      change (if (0 : Fin 2) = 0 then (classify (doubleCoset w)).val i
        else k i - (classify (doubleCoset w)).val i) = firstRow w i at h
      rw [ite_eq_left (rfl : (0 : Fin 2) = 0)] at h
      exact h
    intro w
    constructor
    · intro hw i
      rw [← hrow, hw, hgammaClass]
    · intro hw
      apply classify.injective
      rw [hgammaClass]
      apply Subtype.ext
      funext i
      exact allOnes (classify (doubleCoset w)) (fun j => (hrow w j).trans_le (hw j)) i)
