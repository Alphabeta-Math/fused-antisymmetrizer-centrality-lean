import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ParabolicDoubleCosetMatrices
import FusedCentrality.ParabolicLengthAdditiveDecomposition
import FusedCentrality.UniqueCollisionFreeDoubleCoset

set_option maxHeartbeats 2000000

theorem SurvivingParabolicIntersection : (
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let firstPoint := fun i : Fin r => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
    let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
      DoubleCoset.mk P J
    let isMinimum := fun (L : Subgroup W) (u : W) =>
      ∀ v : W, v ∈ L → length u ≤ length (u * v)
    ∃ gamma : W,
      (∀ (x : Fin m) (hx : x.val < r), gamma x = firstPoint ⟨x.val, hx⟩) ∧
      (∀ j : Fin 2, StrictMonoOn gamma (A j : Set (Fin m))) ∧
      let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
      K = P ⊓ fixingSubgroup W (Set.range firstPoint) ∧
      (∀ d : W, (doubleCoset d = doubleCoset gamma ∧ isMinimum J d) ↔
        ∃ u : W, u ∈ P ∧ isMinimum K u ∧ d = u * gamma) ∧
      ∀ u : W, u ∈ P → isMinimum K u →
        length (u * gamma) = length u + length gamma
) := (
by
  classical
  intro N r hr k hk m W coords firstPoint block part A P J length doubleCoset isMinimum
  -- Alphabeta Math, “Full quantum relative-norm proof,” steps 2 and 4
  -- (article §4, Eq. (9), and §5 after Eq. (10)). Positivity of every
  -- block size makes the all-ones row admissible.
  let ones : {a : Fin r → Nat // (∀ i, a i ≤ k i) ∧ Finset.sum Finset.univ a = r} :=
    ⟨fun _ => 1, ⟨fun i => hk i, by simp⟩⟩
  obtain ⟨_, gamma, hfirst, hmono, hcollisionFree, hgammaMin⟩ :=
    UniqueCollisionFreeDoubleCoset N hr k hk
  -- Only the permutation clauses are needed, so the universe of the
  -- unused coefficient-ring clause can be instantiated at zero.
  obtain ⟨hP, _, representatives, hrepresentatives, _⟩ :=
    ParabolicLengthAdditiveDecomposition.{0} N hr k hk
  let d : W := representatives ones
  obtain ⟨_, hdCells, hdRow, hdMin, _, hdRight⟩ := hrepresentatives ones
  have hdCounts := (hdRow d).mp rfl
  have hdCoset : doubleCoset d = doubleCoset gamma :=
    (hcollisionFree d).mpr (fun i => (hdCounts i).le)
  -- The registered representatives each have a unique length minimum.
  -- This identifies the shuffles directly in the same ambient Fin m.
  -- The supplementary shuffle uniqueness theorem is stated on Fin (r + l)
  -- and would require transport with l = m - r.
  have hdGamma : d = gamma :=
    (hgammaMin d hdCoset).2
      (le_antisymm (hdMin gamma hdCoset.symm).1 (hgammaMin d hdCoset).1)
  obtain ⟨_, _, tableRepresentatives⟩ := ParabolicDoubleCosetMatrices N hr k hk
  obtain ⟨c, _, _, hcCells, hcMin, hcIntersection, _⟩ := tableRepresentatives ones
  have hcCoset : doubleCoset c = doubleCoset d := (hdRow c).mpr (fun i => by
    change (Finset.filter (fun x => block x = i) Finset.univ ∩
      Finset.map (Equiv.toEmbedding c) (A 0)).card = ones.val i
    rw [(hcCells i).1, ← (hdCells i).1]
    exact hdCounts i)
  have hcGammaCoset := hcCoset.trans hdCoset
  have hcGamma : c = gamma :=
    (hgammaMin c hcGammaCoset).2
      (le_antisymm (hcMin gamma hcGammaCoset.symm).1 (hgammaMin c hcGammaCoset).1)
  rw [hcGamma] at hcIntersection
  change (∀ w : W, (doubleCoset w = doubleCoset d ∧ isMinimum J w) ↔
    ∃ u : W, u ∈ P ∧
      isMinimum (P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J) u ∧
      w = u * d ∧ length w = length u + length d) at hdRight
  rw [hdGamma] at hdRight
  -- The reverse implication of the compiled factorization clause takes
  -- length additivity as input. Prove that equality from left minimality
  -- in the double coset, which in fact works for all u in P.
  let cs := TauCeti.permCoxeterSystem m
  let I : Set (Fin (m - 1)) :=
    {i | block (TauCeti.BraidGroup.strand i) = block (TauCeti.BraidGroup.strandSucc i)}
  have hP' : P = cs.parabolic I := hP
  have leftLength (u : W) (hu : u ∈ P) : length (u * gamma) = length u + length gamma := by
    have hu' : u ∈ cs.parabolic I := hP' ▸ hu
    apply cs.length_mul_of_forall_not_isLeftDescent hu'
    intro i hi hdesc
    have hs : cs.simple i ∈ P := hP'.symm ▸ cs.simple_mem_parabolic hi
    have hcoset : doubleCoset (cs.simple i * gamma) = doubleCoset gamma :=
      DoubleCoset.mk_mem_mul ⟨cs.simple i, hs⟩ gamma
    exact (hgammaMin _ hcoset).1.not_gt hdesc
  refine ⟨gamma, hfirst, hmono, ?_⟩
  intro K
  refine ⟨?_, ?_, ?_⟩
  · -- The table supplier gives the pair-color stabilizer. In the first
    -- column its cells are singletons, even for blocks of size one.
    change P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J =
      P ⊓ fixingSubgroup W (Set.range firstPoint)
    rw [hcIntersection]
    have hrm : r ≤ m := calc
      r = Finset.sum Finset.univ (fun _ : Fin r => 1) := by simp
      _ ≤ Finset.sum Finset.univ k := Finset.sum_le_sum (fun i _ => hk i)
      _ = m := rfl
    have startPart (x : Fin m) :
        part (gamma.symm x) = 0 ↔ x ∈ Set.range firstPoint := by
      constructor
      · intro hx
        have hcut : (gamma.symm x).val < r := by simpa [part] using hx
        exact ⟨⟨_, hcut⟩,
          (hfirst (gamma.symm x) hcut).symm.trans (gamma.apply_symm_apply x)⟩
      · rintro ⟨i, rfl⟩
        let y : Fin m := ⟨i.val, i.isLt.trans_le hrm⟩
        have hy : gamma y = firstPoint i := hfirst y i.isLt
        rw [← hy, Equiv.symm_apply_apply]
        exact ite_eq_left i.isLt
    have blockFirst (i : Fin r) : block (firstPoint i) = i := by
      change ((finSigmaFinEquiv (n := k)).symm
        (finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩)).1 = i
      rw [Equiv.symm_apply_apply]
    ext w
    rw [Subgroup.mem_inf, TauCeti.mem_fiberSubgroup, mem_fixingSubgroup_iff]
    change (∀ x, (block (w x), part (gamma.symm (w x))) =
        (block x, part (gamma.symm x))) ↔
      (∀ x, block (w x) = block x) ∧ (∀ x ∈ Set.range firstPoint, w x = x)
    constructor
    · intro hw
      refine ⟨fun x => congrArg Prod.fst (hw x), ?_⟩
      rintro _ ⟨i, rfl⟩
      have hi : part (gamma.symm (firstPoint i)) = 0 :=
        (startPart _).mpr ⟨i, rfl⟩
      have hwi : part (gamma.symm (w (firstPoint i))) = 0 :=
        (congrArg Prod.snd (hw (firstPoint i))).trans hi
      obtain ⟨j, hj⟩ := (startPart _).mp hwi
      have hji : j = i := by
        simpa only [← hj, blockFirst] using congrArg Prod.fst (hw (firstPoint i))
      exact hj.symm.trans (congrArg firstPoint hji)
    · rintro ⟨hblock, hfix⟩ x
      refine Prod.ext (hblock x) ?_
      have hsame : (w x ∈ Set.range firstPoint) ↔ x ∈ Set.range firstPoint := by
        constructor
        · intro hx
          have h : w (w x) = w x := hfix (w x) hx
          exact w.injective h ▸ hx
        · intro hx
          rwa [hfix x hx]
      have hzero : part (gamma.symm (w x)) = 0 ↔ part (gamma.symm x) = 0 :=
        (startPart _).trans (hsame.trans (startPart _).symm)
      have hpart (y : Fin m) : part y = 0 ↔ y.val < r := by simp [part]
      by_cases hx : (gamma.symm x).val < r
      · exact (hzero.mpr ((hpart _).mpr hx)).trans ((hpart _).mpr hx).symm
      · have hwx : ¬ (gamma.symm (w x)).val < r :=
          fun h => hx ((hpart _).mp (hzero.mp ((hpart _).mpr h)))
        exact (ite_eq_right hwx).trans (ite_eq_right hx).symm
  · -- Step 4 uses exactly the right-J and right-K minima from the
    -- length-additive factorization, with the common representative gamma.
    intro w
    constructor
    · intro hw
      obtain ⟨u, hu, hmin, heq, _⟩ := (hdRight w).mp hw
      exact ⟨u, hu, hmin, heq⟩
    · rintro ⟨u, hu, hmin, rfl⟩
      exact (hdRight (u * gamma)).mpr ⟨u, hu, hmin, rfl, leftLength u hu⟩
  · intro u hu _
    exact leftLength u hu
)

#print axioms SurvivingParabolicIntersection
