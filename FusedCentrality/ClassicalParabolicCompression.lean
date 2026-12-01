import Mathlib
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ClassicalSubsetSandwich
import FusedCentrality.ParabolicCurlPoincareIndex
import FusedCentrality.FusedAntisymmetrizerIdentification
import FusedCentrality.SurvivingParabolicIntersection

set_option maxHeartbeats 2000000

private theorem classicalCompression_cardTransversals {r : Nat} {k : Fin r → Nat}
    {α : Type*} [Fintype α] [DecidableEq α] (coord : (Σ i, Fin (k i)) ≃ α)
    (transversal : Finset α → Prop)
    [DecidablePred transversal]
    (htransversal : ∀ S, transversal S ↔
      ∀ i : Fin r, ∃! x : α, x ∈ S ∧ (coord.symm x).1 = i) :
    ((Finset.univ.powersetCard r).filter transversal).card = ∏ i, k i := by
  classical
  let survivors := (Finset.univ.powersetCard r).filter transversal
  let point (s : ∀ i, Fin (k i)) (i : Fin r) : α := coord ⟨i, s i⟩
  have block_point (s : ∀ i, Fin (k i)) (i : Fin r) :
      (coord.symm (point s i)).1 = i := by
    simp [point]
  have point_injective (s : ∀ i, Fin (k i)) : Function.Injective (point s) := by
    intro i j hij
    simpa only [block_point] using congrArg (fun x => (coord.symm x).1) hij
  let assemble (s : ∀ i, Fin (k i)) : ↥survivors :=
    ⟨Finset.univ.image (point s), by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ (point_injective s), Finset.card_univ, Fintype.card_fin]
      · apply (htransversal _).mpr
        intro i
        refine ⟨point s i, ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, block_point s i⟩, ?_⟩
        rintro x ⟨hx, hxi⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        rw [block_point] at hxi
        rw [hxi]⟩
  have hinj : Function.Injective assemble := by
    intro s t hst
    funext i
    have hm : point s i ∈ Finset.univ.image (point t) := by
      change point s i ∈ (assemble t).val
      rw [← hst]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have hji : j = i := by
      simpa only [block_point] using congrArg (fun x => (coord.symm x).1) hj
    subst j
    have hcoord := coord.injective (show coord ⟨i, t i⟩ = coord ⟨i, s i⟩ from hj)
    exact (eq_of_heq (Sigma.mk.inj_iff.mp hcoord).2).symm
  have hsurj : Function.Surjective assemble := by
    intro S
    have hS := (htransversal S.val).mp (Finset.mem_filter.mp S.property).2
    have hex (i : Fin r) : ∃ a : Fin (k i), coord ⟨i, a⟩ ∈ S.val := by
      obtain ⟨x, ⟨hx, hxi⟩, _⟩ := hS i
      obtain ⟨⟨j, a⟩, rfl⟩ := coord.surjective x
      simp only [Equiv.symm_apply_apply] at hxi
      subst j
      exact ⟨a, hx⟩
    let s (i : Fin r) := Classical.choose (hex i)
    have hs (i : Fin r) : point s i ∈ S.val := Classical.choose_spec (hex i)
    refine ⟨s, Subtype.ext ?_⟩
    change Finset.univ.image (point s) = S.val
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact hs i
    · intro hx
      let i := (coord.symm x).1
      obtain ⟨y, _, hy⟩ := hS i
      exact ⟨i, Finset.mem_univ _,
        (hy _ ⟨hs i, block_point s i⟩).trans (hy _ ⟨hx, rfl⟩).symm⟩
  change survivors.card = _
  rw [← Fintype.card_coe, ← Fintype.card_congr (Equiv.ofBijective assemble ⟨hinj, hsurj⟩)]
  simp only [Fintype.card_pi, Fintype.card_fin]

theorem ClassicalParabolicCompression : (
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let QP := Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex))
    ∀ (hQP : IsUnit QP),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let A := MonoidAlgebra Complex W
      let basis := MonoidAlgebra.of Complex W
      let block := fun x : Fin m => (Equiv.symm (_root_.finSigmaFinEquiv (n := k)) x).1
      let firstPoint := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let P := TauCeti.fiberSubgroup block
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : A := (↑((IsUnit.unit hQP)⁻¹) : Complex) •
        Finset.sum Finset.univ (fun p : ↥P => basis (Subtype.val p))
      let subsets := Finset.powersetCard r (Finset.univ : Finset (Fin m))
      let supported := fun S : Finset (Fin m) =>
        Finset.filter (fun w : W => Equiv.Perm.support w ⊆ S) Finset.univ
      let sign := fun w : W => ((Equiv.Perm.sign w : Int) : Complex)
      let A_S : Finset (Fin m) → A := fun S =>
        Finset.sum (supported S) (fun w => MonoidAlgebra.single w (sign w))
      let C_r : A := Finset.sum subsets A_S
      let initial := Finset.filter (fun x : Fin m => x.val < r) Finset.univ
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let gamma : W :=
        List.prod (List.map (CoxeterSystem.simple (TauCeti.permCoxeterSystem m)) word)
      let X : A := e * basis gamma * A_S initial * basis (gamma⁻¹) * e
      let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
      let J := TauCeti.fiberSubgroup part
      let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
      let transversal := fun S : Finset (Fin m) =>
        ∀ i : Fin r, ∃! x : Fin m, x ∈ S ∧ block x = i
      letI : DecidablePred transversal := Classical.decPred transversal
      let beta := Finset.prod Finset.univ k
      e * C_r * e = (beta : Complex) • X ∧
      K = P ⊓ _root_.fixingSubgroup W (Set.range firstPoint) ∧
      Subgroup.relIndex K P = beta ∧
      Finset.card (Finset.filter transversal subsets) = beta
) :=
((by
  classical
  intro N r hr k hk QP hQP m W A basis block firstPoint P e subsets supported sign A_S C_r
    initial b word gamma X part J K transversal beta
  let _ : DecidablePred transversal := Classical.decPred transversal
  -- Alphabeta Math, §6, p. 7. Use the collision and transversal clauses of
  -- ClassicalSubsetSandwich (Steps 3–4) for the same complex symmetrizer and the
  -- same ordered word, so the surviving compressed term is already X.
  obtain ⟨_, _, _, _, vanish, toTransversal, _, survive⟩ :=
    ClassicalSubsetSandwich N hr k hk hQP
  -- Count the actual surviving subsets by assembling one point per block.
  -- The ordinary curl count below is a separate clause about cosets.
  have hcount : (subsets.filter transversal).card = beta :=
    classicalCompression_cardTransversals (_root_.finSigmaFinEquiv (n := k)) transversal
      (fun _ => Iff.rfl)
  have hsum : e * C_r * e = (beta : Complex) • X := by
    change e * (∑ S ∈ subsets, A_S S) * e = _
    rw [Finset.mul_sum, Finset.sum_mul]
    calc
      (∑ S ∈ subsets, e * A_S S * e) =
          ∑ S ∈ subsets, if transversal S then X else 0 := by
        apply Finset.sum_congr rfl
        intro S hS
        by_cases hT : transversal S
        · rw [ite_eq_left hT]
          exact (survive S hS hT).1
        · rw [ite_eq_right hT]
          apply vanish S hS
          by_contra hn
          exact hT (toTransversal S hS hn)
      _ = ∑ _S ∈ subsets.filter transversal, X := by rw [Finset.sum_filter]
      _ = (beta : Complex) • X := by
        rw [Finset.sum_const, hcount, Nat.cast_smul_eq_nsmul]
  -- The reference to (10) in Section 6 uses the same intersection as
  -- Step 4 (Proposition 5.1). Check the permutation word of (5) against
  -- the supplier's shuffle in the group, where wordProd is the product
  -- of simple permutations. Only suffix monotonicity is needed.
  obtain ⟨g, hfirst, hmono, hgK, _, _⟩ :=
    SurvivingParabolicIntersection N hr k hk
  have htail : StrictMonoOn g {x : Fin m | r ≤ x.val} := by
    intro x hx y hy hxy
    apply hmono (1 : Fin 2) _ _ hxy
    · change x ∈ Finset.filter (fun z : Fin m => part z = 1) Finset.univ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right (Nat.not_lt.mpr hx)⟩
    · change y ∈ Finset.filter (fun z : Fin m => part z = 1) Finset.univ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right (Nat.not_lt.mpr hy)⟩
  have hword : gamma = g :=
    (FusedAntisymmetrizerWord.wordProd_blockStartShuffle k hk g hfirst htail).1
  have hK : K = P ⊓ _root_.fixingSubgroup W (Set.range firstPoint) := by
    change P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J = _
    rw [hword]
    exact hgK
  -- For the ordinary curl value use only the relative-index clause
  -- of Step 4, at q = 1. The q-integers at one are their natural sizes,
  -- and the product within each block is the factorial in QP.
  have hQPone : IsUnit (∏ i : Fin r, ∏ j ∈ Finset.range (k i),
      ∑ t ∈ Finset.range (j + 1), (((1 : Complexˣ) : Complex) ^ 2) ^ t) := by
    convert hQP using 1
    change (∏ i : Fin r, ∏ j ∈ Finset.range (k i),
      ∑ t ∈ Finset.range (j + 1), (((1 : Complexˣ) : Complex) ^ 2) ^ t) =
      ∏ i : Fin r, (Nat.factorial (k i) : Complex)
    apply Finset.prod_congr rfl
    intro i _
    simp only [Units.val_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hindex : Subgroup.relIndex (P ⊓ _root_.fixingSubgroup W (Set.range firstPoint)) P = beta :=
    (ParabolicCurlPoincareIndex Complex 1 N hr k hk hQPone).2.1
  exact ⟨hsum, hK, hK.symm ▸ hindex, hcount⟩))
