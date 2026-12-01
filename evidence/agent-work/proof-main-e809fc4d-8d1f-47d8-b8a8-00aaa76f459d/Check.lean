import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.ClassicalCentralSubsetSum
import FusedCentrality.FusedAntisymmetrizerIdentification
import FusedCentrality.ParabolicSymmetrizer

set_option maxHeartbeats 2000000

namespace ClassicalSubsetSandwichAux

open MackeyDiagrams

section DotEvaluation

variable {R U : Type*} [CommSemiring R] [Group U]

private noncomputable def coordinates :
    ((↥(⊤ : Subgroup U)) →₀ R) ≃ₗ[R] MonoidAlgebra R U :=
  (Finsupp.domLCongr (R := R) (Subgroup.topEquiv (G := U)).toEquiv).trans
    (MonoidAlgebra.coeffLinearEquiv R).symm

private theorem coordinates_single (x : ↥(⊤ : Subgroup U)) (c : R) :
    coordinates (Finsupp.single x c) = MonoidAlgebra.single (Subgroup.topEquiv x) c := by
  unfold coordinates
  rw [LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  rfl

variable {a : ConjEmbedding (⊥ : Subgroup U) (⊤ : Subgroup U)}

private noncomputable def weight : DotLabel R a a →ₗ[R] MonoidAlgebra R U :=
  Finsupp.lsum R fun d =>
    (LinearMap.id : R →ₗ[R] R).smulRight (MonoidAlgebra.of R U (Subgroup.topEquiv d.element))

private theorem weight_single (d : Dot a a) (c : R) :
    weight (Finsupp.single d c) = MonoidAlgebra.single (Subgroup.topEquiv d.element) c := by
  rw [weight, Finsupp.lsum_single]
  simp [MonoidAlgebra.of_apply]

private theorem evaluate_label (label : DotLabel R a a) :
    let E : ((↥(⊤ : Subgroup U)) →₀ R) ≃ₗ[R] MonoidAlgebra R U := coordinates
    E.toLinearMap.comp
      (label.upDrawing.interpret.eval.toLinearMap.comp E.symm.toLinearMap) =
        LinearMap.mulRight R (weight label) := by
  intro E
  apply (MonoidAlgebra.basis U R).ext
  intro y
  change E (label.upDrawing.interpret.eval.toLinearMap
    (E.symm (MonoidAlgebra.single y 1))) = MonoidAlgebra.single y 1 * weight label
  have hinv : E.symm (MonoidAlgebra.single y 1) =
      Finsupp.single (Subgroup.topEquiv.symm y) 1 := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (coordinates_single (Subgroup.topEquiv.symm y) (1 : R)).trans
      (congrArg (fun x => MonoidAlgebra.single x (1 : R)) (MulEquiv.apply_symm_apply _ _)) |>.symm
  -- The owner finite-label basis theorem already extends the eligible
  -- source-1 singleton computation to the support of this drawing.
  rw [hinv, DotLabel.upDrawing_basis]
  change E ((label.support.val.toList.map _).sum) = _
  rw [Multiset.sum_map_toList]
  change E (∑ d ∈ label.support, label d •
    Finsupp.single (Subgroup.topEquiv.symm y * d.element) 1) = _
  rw [map_sum]
  unfold weight
  rw [Finsupp.lsum_apply]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change E (label d • Finsupp.single (Subgroup.topEquiv.symm y * d.element) 1) =
    MonoidAlgebra.single y 1 *
      (label d • MonoidAlgebra.of R U (Subgroup.topEquiv d.element))
  rw [map_smul, mul_smul_comm]
  change label d • coordinates (Finsupp.single (Subgroup.topEquiv.symm y * d.element) 1) = _
  rw [coordinates_single, map_mul, MulEquiv.apply_symm_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, one_mul]

end DotEvaluation

end ClassicalSubsetSandwichAux

theorem ClassicalSubsetSandwich : (
∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let QP := Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex))
    ∀ (hQP : IsUnit QP),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let A := MonoidAlgebra Complex W
      let basis := MonoidAlgebra.of Complex W
      let block := fun x : Fin m => (Equiv.symm (_root_.finSigmaFinEquiv (n := k)) x).1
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
      let act := fun (g : W) (S : Finset (Fin m)) => Finset.image (fun x => g x) S
      let collision := fun S : Finset (Fin m) =>
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ block x = block y
      let transversal := fun S : Finset (Fin m) =>
        ∀ i : Fin r, ∃! x : Fin m, x ∈ S ∧ block x = i
      let G : Subgroup W := ⊤
      let regular : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup W) G :=
        MackeyDiagrams.ConjEmbedding.ofConjugator (1 : W) (fun _ => Subgroup.mem_top _)
      let subsetLabel : Finset (Fin m) → MackeyDiagrams.DotLabel Complex regular regular :=
        fun S => Finset.sum (supported S) (fun w =>
          Finsupp.single (OwnerReuse.regularSourceDot regular ⟨w, Subgroup.mem_top w⟩) (sign w))
      let totalLabel := Finset.sum subsets subsetLabel
      let transport : (↥G →₀ Complex) ≃ₗ[Complex] A :=
        LinearEquiv.trans
          (Finsupp.domLCongr (R := Complex) (MulEquiv.toEquiv (Subgroup.topEquiv (G := W))))
          (LinearEquiv.symm (MonoidAlgebra.coeffLinearEquiv Complex))
      let toAlgebra : (↥G →₀ Complex) →ₗ[Complex] A := LinearEquiv.toLinearMap transport
      let fromAlgebra : A →ₗ[Complex] (↥G →₀ Complex) :=
        LinearEquiv.toLinearMap (LinearEquiv.symm transport)
      let evaluate : MackeyDiagrams.DotLabel Complex regular regular → A →ₗ[Complex] A :=
        fun label =>
          let drawing := MackeyDiagrams.DotLabel.upDrawing label
          let eval : (↥G →₀ Complex) →ₗ[Complex] (↥G →₀ Complex) :=
            MackeyDiagrams.Biset.Hom.toLinearMap
              (MackeyDiagrams.ScopedDiagram.eval (MackeyDiagrams.LabelledDrawing.interpret drawing))
          LinearMap.comp toAlgebra (LinearMap.comp eval fromAlgebra)
      let compress := fun label =>
        LinearMap.comp (LinearMap.mulRight Complex e)
          (LinearMap.comp (evaluate label) (LinearMap.mulRight Complex e))
      (∀ S ∈ subsets, evaluate (subsetLabel S) = LinearMap.mulRight Complex (A_S S)) ∧
      evaluate totalLabel = LinearMap.mulRight Complex C_r ∧
      (∀ (g : W) (S : Finset (Fin m)), S ∈ subsets →
        basis g * A_S S * basis (g⁻¹) = A_S (act g S)) ∧
      (∀ x : A, Commute C_r x) ∧
      (∀ S ∈ subsets, collision S → e * A_S S * e = 0) ∧
      (∀ S ∈ subsets, ¬ collision S → transversal S) ∧
      (∀ S T : Finset (Fin m), transversal S → transversal T →
        ∃ p : ↥P, act (Subtype.val p) S = T) ∧
      (∀ S ∈ subsets, transversal S →
        e * A_S S * e = X ∧ compress (subsetLabel S) = LinearMap.mulRight Complex X)
) :=
(by
  classical
  intro N r hr k hk QP hQP m W A basis block P e subsets supported sign A_S C_r
    initial b word gamma X act collision transversal G regular subsetLabel totalLabel
    transport toAlgebra fromAlgebra evaluate compress
  let _ : Fintype ↥P := Fintype.ofFinite ↥P
  -- Alphabeta Math, §6, p. 7, expands the classical argument of §2.
  -- Step 1 uses the actual scoped up drawing. Its owner basis theorem
  -- already sums the singleton evaluations, so a second induction on the
  -- label is unnecessary. Transport is exactly the one in the statement.
  have eval_weight (label : MackeyDiagrams.DotLabel Complex regular regular) :
      evaluate label = LinearMap.mulRight Complex (ClassicalSubsetSandwichAux.weight label) :=
    ClassicalSubsetSandwichAux.evaluate_label label
  have subset_weight (S : Finset (Fin m)) :
      ClassicalSubsetSandwichAux.weight (subsetLabel S) = A_S S := by
    simp only [subsetLabel, A_S, map_sum, ClassicalSubsetSandwichAux.weight_single]
    rfl
  have eval_subset (S : Finset (Fin m)) :
      evaluate (subsetLabel S) = LinearMap.mulRight Complex (A_S S) := by
    rw [eval_weight, subset_weight]
  have eval_total : evaluate totalLabel = LinearMap.mulRight Complex C_r := by
    rw [eval_weight]
    congr 1
    simp only [totalLabel, C_r, map_sum, subset_weight]
  -- Step 2 reindexes the support filter by conjugation. The registered
  -- central-subset supplier gives centrality of the sum over the whole orbit.
  have conjugate (g : W) (S : Finset (Fin m)) :
      basis g * A_S S * basis (g⁻¹) = A_S (act g S) := by
    simp only [A_S, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_equiv (MulAut.conj g).toEquiv ?_ ?_
    · intro w
      change
        w ∈ supported S ↔ g * w * g⁻¹ ∈ supported (act g S)
      have himage : act g S = S.map g.toEmbedding := by
        symm
        exact Finset.map_eq_image g.toEmbedding S
      simp only [supported, Finset.mem_filter, Finset.mem_univ, true_and, himage]
      rw [Equiv.Perm.support_conj (σ := g) (τ := w), Finset.map_subset_map]
    · intro w _
      have hs : Equiv.Perm.sign (g * w * g⁻¹) = Equiv.Perm.sign w := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, map_inv,
          mul_comm (Equiv.Perm.sign g) (Equiv.Perm.sign w), mul_assoc,
          mul_inv_cancel, mul_one]
      change MonoidAlgebra.single g (1 : Complex) * MonoidAlgebra.single w (sign w) *
          MonoidAlgebra.single g⁻¹ 1 = MonoidAlgebra.single (g * w * g⁻¹) (sign (g * w * g⁻¹))
      simp only [sign, hs, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  -- Step 3 uses the classical specialization of the symmetrizer action
  -- directly: multiplying the normalized average reindexes the finite group.
  -- Thus the Hecke supplier's action needs no specialization adapter here.
  have absorb (p : ↥P) : e * basis p.val = e ∧ basis p.val * e = e := by
    constructor
    · simp only [e, smul_mul_assoc, Finset.sum_mul, ← map_mul]
      congr 1
      exact Equiv.sum_comp (Equiv.mulRight p) (fun x : ↥P => basis x.val)
    · simp only [e, mul_smul_comm, Finset.mul_sum, ← map_mul]
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft p) (fun x : ↥P => basis x.val)
  -- A collision supplies a sign-reversing transposition in the averaging
  -- subgroup. Left translation preserves the exact finite support filter.
  have cancel (S : Finset (Fin m)) (hS : collision S) : e * A_S S * e = 0 := by
    obtain ⟨x, hx, y, hy, hxy, hblock⟩ := hS
    let t : W := Equiv.swap x y
    have htP : t ∈ P := TauCeti.swap_mem_fiberSubgroup hblock
    have htS : t.support ⊆ S := by
      change (Equiv.swap x y).support ⊆ S
      rw [Equiv.Perm.support_swap hxy, Finset.insert_subset_iff]
      exact ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    have hstable (w : W) (hw : w.support ⊆ S) : (t * w).support ⊆ S :=
      (Equiv.Perm.support_mul_le t w).trans (Finset.union_subset htS hw)
    have hrwt : basis t * A_S S = - A_S S := by
      simp only [A_S, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_equiv (Equiv.mulLeft t) ?_ ?_
      · intro w
        change w ∈ supported S ↔ t * w ∈ supported S
        simp only [supported, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hstable w, fun h => ?_⟩
        have htw := hstable (t * w) h
        change (Equiv.swap x y * (Equiv.swap x y * w)).support ⊆ S at htw
        simpa only [← mul_assoc, Equiv.swap_mul_self, one_mul] using htw
      · intro w _
        have hsign : sign (t * w) = - sign w := by
          dsimp only [sign]
          rw [Equiv.Perm.sign_mul, show Equiv.Perm.sign t = -1 from Equiv.Perm.sign_swap hxy]
          simp
        change MonoidAlgebra.single t (1 : Complex) * MonoidAlgebra.single w (sign w) =
          -MonoidAlgebra.single (t * w) (sign (t * w))
        simp only [hsign, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_neg, neg_neg]
    have hsand : e * A_S S * e = -(e * A_S S * e) := by
      calc
        e * A_S S * e = (e * basis t) * A_S S * e := by rw [(absorb ⟨t, htP⟩).1]
        _ = -(e * A_S S * e) := by rw [mul_assoc e, hrwt, mul_neg, neg_mul]
    have htwo : (2 : Complex) • (e * A_S S * e) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hsand
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  -- Step 4. The collision-free block map is an injection between finite
  -- types of the same cardinality. Inside each block a swap sends one chosen
  -- representative to the other, even when the two representatives coincide.
  have to_transversal (S : Finset (Fin m)) (hS : S ∈ subsets) (hc : ¬collision S) :
      transversal S := by
    have hcard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    let f : ↥S → Fin r := fun x => block x.val
    have hfi : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      by_contra hn
      exact hc ⟨x.val, x.property, y.val, y.property, hn, hxy⟩
    have hcard' : Fintype.card ↥S = Fintype.card (Fin r) := by simp [hcard]
    have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, hcard'⟩).2
    intro i
    obtain ⟨x, hx⟩ := hsur i
    exact ⟨x.val, ⟨x.property, hx⟩, fun y hy => congrArg (fun z : ↥S => z.val) (hfi (show f ⟨y, hy.1⟩ = f x from hy.2.trans hx.symm))⟩
  have transitive (S T : Finset (Fin m)) (hS : transversal S) (hT : transversal T) :
      ∃ p : ↥P, act p.val S = T := by
    let x (i : Fin r) := Classical.choose (hS i)
    let y (i : Fin r) := Classical.choose (hT i)
    have hx (i : Fin r) : x i ∈ S ∧ block (x i) = i := (Classical.choose_spec (hS i)).1
    have hy (i : Fin r) : y i ∈ T ∧ block (y i) = i := (Classical.choose_spec (hT i)).1
    let fiberPerm (i : Fin r) : Equiv.Perm {z : Fin m // block z = i} :=
      Equiv.swap ⟨x i, (hx i).2⟩ ⟨y i, (hy i).2⟩
    let p : ↥P := (TauCeti.fiberSubgroupMulEquivPiPerm block).symm fiberPerm
    have hp_apply (z : Fin m) (i : Fin r) (hz : block z = i) :
        p.val z = (fiberPerm i ⟨z, hz⟩).val := by
      subst i
      exact TauCeti.fiberSubgroupMulEquivPiPerm_symm_apply block fiberPerm z
    have hxy (i : Fin r) : p.val (x i) = y i := by
      rw [hp_apply (x i) i (hx i).2]
      change (Equiv.swap (⟨x i, (hx i).2⟩ : {z // block z = i})
        ⟨y i, (hy i).2⟩ ⟨x i, (hx i).2⟩).val = y i
      rw [Equiv.swap_apply_left]
    refine ⟨p, ?_⟩
    ext z
    change z ∈ S.image p.val ↔ z ∈ T
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have heq : u = x (block u) := (Classical.choose_spec (hS (block u))).2 u ⟨hu, rfl⟩
      have heq' := (congrArg (fun v => p.val v) heq).trans (hxy (block u))
      exact heq'.symm ▸ (hy (block u)).1
    · intro hz
      refine ⟨x (block z), (hx (block z)).1, ?_⟩
      rw [hxy]
      exact ((Classical.choose_spec (hT (block z))).2 z ⟨hz, rfl⟩).symm
  -- The representative in §6 is the block-start transversal of Eq. (5).
  -- Apply the registered fused identification at q = 1, then its group-word
  -- helper with the supplied first images and increasing tail.
  let first (i : Fin r) : Fin m := _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
  have hqP : IsUnit (Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j =>
        Finset.sum (Finset.range (j + 1)) (fun n => (((1 : Units Complex) : Complex) ^ 2) ^ n)))) := by
    apply isUnit_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp
    exact_mod_cast (Nat.succ_ne_zero j)
  obtain ⟨g, hfirst, htail, _⟩ :=
    FusedAntisymmetrizerIdentification Complex (1 : Units Complex) N hr k hk hqP
  have hgamma : gamma = g :=
    (FusedAntisymmetrizerWord.wordProd_blockStartShuffle k hk g hfirst htail).1
  have hmr : r ≤ m := by
    calc
      r = ∑ _i : Fin r, (1 : Nat) := by simp
      _ ≤ m := Finset.sum_le_sum (fun i _ => hk i)
  have hstart_img : act gamma initial = Finset.univ.image first := by
    ext z
    change z ∈ initial.image gamma ↔ z ∈ Finset.univ.image first
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxr : x.val < r := (Finset.mem_filter.mp hx).2
      exact ⟨⟨x.val, hxr⟩, (hfirst x hxr).symm.trans (congrArg (fun u : W => u x) hgamma.symm)⟩
    · rintro ⟨i, rfl⟩
      let x : Fin m := ⟨i.val, i.isLt.trans_le hmr⟩
      have hxr : x.val < r := i.isLt
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxr⟩, ?_⟩
      rw [hgamma, hfirst x hxr]
  have hfirst_block (i : Fin r) : block (first i) = i := by
    change ((_root_.finSigmaFinEquiv (n := k)).symm
      (_root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩)).1 = i
    rw [Equiv.symm_apply_apply]
  have ht0 : transversal (act gamma initial) := by
    rw [hstart_img]
    intro i
    refine ⟨first i, ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hfirst_block i⟩, ?_⟩
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy.1
    exact congrArg first ((hfirst_block j).symm.trans hy.2)
  have hX : e * A_S (act gamma initial) * e = X := by
    rw [← conjugate gamma initial]
    simp only [X, mul_assoc]
  refine ⟨fun S _ => eval_subset S, eval_total, fun g S _ => conjugate g S,
    ClassicalCentralSubsetSum N hr k hk hQP, fun S _ => cancel S, to_transversal, transitive, ?_⟩
  intro S _ hS
  obtain ⟨p, hp⟩ := transitive (act gamma initial) S ht0 hS
  have hs : e * A_S S * e = X := by
    rw [← hp, ← conjugate p.val]
    have left := (absorb p).1
    have right : basis (p.val⁻¹) * e = e := (absorb p⁻¹).2
    calc
      e * (basis p.val * A_S (act gamma initial) * basis (p.val⁻¹)) * e =
          (e * basis p.val) * A_S (act gamma initial) * (basis (p.val⁻¹) * e) := by
        simp only [mul_assoc]
      _ = X := by rw [left, right, hX]
  refine ⟨hs, ?_⟩
  -- Both boundary projectors are right multiplication on the regular strand.
  -- Read off the order by evaluating the actual composite on a vector.
  apply LinearMap.ext
  intro x
  change (evaluate (subsetLabel S)) (x * e) * e = x * X
  rw [eval_subset]
  change (x * e) * A_S S * e = x * X
  simpa only [mul_assoc] using congrArg (fun y : A => x * y) hs)
