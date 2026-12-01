import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.HeckeStandardBasisMultiplication
import FusedCentrality.BalancedTensorUniversalProperty

set_option maxHeartbeats 2000000

/-
The unequal-coefficient operator proofs adapt the Tau Ceti contributors'
Coxeter/Hecke/Operator.lean at b2350004c40546f72a9ed4f47921b94b9517174e
(Apache-2.0). The spanning and evaluation arguments also follow their
Coxeter/Hecke/Basic.lean and Basis.lean at f6a70c1b68fb4b512b07b51ae3725c4785d8a768
(Apache-2.0), adapted here to the split quadratic quotient.
-/
namespace ParabolicHeckeLocal

open CoxeterSystem Finsupp

-- Alphabeta Math lem-hh-commuting-left-right-hecke-length-operators, steps 1.1–3.1.
-- Use a separate coefficient at
-- each generator. The parity character supplies the equality at the two exceptional
-- strong-exchange configurations in the Tau Ceti one-coefficient argument.
private theorem equalColor {B W C : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (color : B → C)
    (oddColor : ∀ i j, i ≠ j → Odd (M.M i j) → color i = color j)
    {i j : B} {w : W} (h : cs.simple i * w = w * cs.simple j) :
    color i = color j := by
  classical
  let f (k : B) : Multiplicative (ZMod 2) :=
    Multiplicative.ofAdd (if color k = color i then 1 else 0)
  have twice (x : ZMod 2) : x + x = 0 := by
    rw [← two_mul]
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [htwo, zero_mul]
  have liftable : CoxeterMatrix.IsLiftable M f := by
    intro a b
    change Multiplicative.ofAdd (M.M a b • ((f a).toAdd + (f b).toAdd)) = 1
    apply congrArg Multiplicative.ofAdd (show _ = (0 : ZMod 2) from ?_)
    -- A zero matrix entry is included in the even case with k = 0.
    rcases Nat.even_or_odd (M.M a b) with ⟨k, hk⟩ | ho
    · rw [hk, add_nsmul, ← nsmul_add, twice, nsmul_zero]
    · have he : color a = color b := by
        by_cases hab : a = b
        · exact congrArg color hab
        · exact oddColor a b hab ho
      change M.M a b • ((if color a = color i then 1 else 0 : ZMod 2) +
        (if color b = color i then 1 else 0 : ZMod 2)) = 0
      rw [he, twice, nsmul_zero]
  let chi := cs.lift ⟨f, liftable⟩
  have hh := congrArg chi h
  change chi (cs.simple i * w) = chi (w * cs.simple j) at hh
  rw [map_mul, map_mul, mul_comm (chi w), mul_right_cancel_iff] at hh
  simp only [chi, CoxeterSystem.lift_apply_simple] at hh
  by_contra hne
  have hh' := congrArg Multiplicative.toAdd hh
  change (if color i = color i then 1 else 0 : ZMod 2) =
    (if color j = color i then 1 else 0) at hh'
  simp [Ne.symm hne] at hh'

section Operators

variable {B W R : Type*} [Group W] [CommSemiring R] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (c : B → R)

local notation "L" => fun i => cs.heckeLeftMul (c i) i
local notation "Q" => fun i => cs.heckeRightMul (c i) i

private theorem commuteOperators
    (compatible : ∀ i j w, cs.simple i * w = w * cs.simple j → c i = c j)
    (i j : B) : Commute (L i) (Q j) := by
  refine Finsupp.lhom_ext fun w r ↦ ?_
  simp only [mul_apply_eq_comp]
  have hl := cs.length_simple_mul w i
  have hr := cs.length_mul_simple w j
  have hlr := cs.length_simple_mul (w * cs.simple j) i
  have hrl := cs.length_mul_simple (cs.simple i * w) j
  have hkey := cs.simple_mul_eq_mul_simple_of_length_eq (i := i) (j := j) (w := w)
  rw [mul_assoc] at hrl hkey
  by_cases h₁ : cs.IsLeftDescent w i <;> by_cases h₂ : cs.IsRightDescent w j <;>
    by_cases h₃ : cs.IsLeftDescent (w * cs.simple j) i <;>
    by_cases h₄ : cs.IsRightDescent (cs.simple i * w) j <;>
    simp only [heckeLeftMul_single_of_isLeftDescent, heckeLeftMul_single_of_not_isLeftDescent,
      heckeRightMul_single_of_isRightDescent, heckeRightMul_single_of_not_isRightDescent, h₁, h₂,
      h₃, h₄, not_false_eq_true, map_add, map_smul, smul_add, mul_assoc] <;>
    simp only [isLeftDescent_iff, isRightDescent_iff, mul_assoc] at h₁ h₂ h₃ h₄
  all_goals first
    | omega
    | (have he := hkey (by omega) (by omega)
       rw [he, compatible i j w he])
    | (simp only [smul_smul, mul_comm (c j) (c i)]; abel1)

private theorem extOperators {f g : Module.End R (W →₀ R)}
    (hf : ∀ j, Commute f (Q j)) (hg : ∀ j, Commute g (Q j))
    (h : f (single 1 1) = g (single 1 1)) : f = g := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  induction hn : cs.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = 1
    · rw [hw, h]
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
    have hj' := cs.isRightDescent_iff_not_isRightDescent_mul.mp hj
    have hsingle : single w (1 : R) = Q j (single (w * cs.simple j) 1) := by
      rw [heckeRightMul_single_of_not_isRightDescent hj', cs.simple_mul_simple_cancel_right]
    have hlt : cs.length (w * cs.simple j) < n := hn ▸ hj
    rw [hsingle, ← mul_apply_eq_comp, (hf j).eq, mul_apply_eq_comp,
      ih _ hlt _ rfl, ← mul_apply_eq_comp, ← (hg j).eq,
      mul_apply_eq_comp]

private theorem reducedOperators {word : List B} (hword : cs.IsReduced word) :
    (word.map L).prod (single 1 1) = single (cs.wordProd word) 1 := by
  induction word with
  | nil => simp
  | cons i word ih =>
    have htail : cs.IsReduced word := by simpa using hword.drop 1
    have hi : ¬cs.IsLeftDescent (cs.wordProd word) i := by
      rw [cs.not_isLeftDescent_iff, ← cs.wordProd_cons, hword.eq, htail.eq, List.length_cons]
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih htail,
      heckeLeftMul_single_of_not_isLeftDescent hi, cs.wordProd_cons]

private theorem braidOperators
    (compatible : ∀ i j w, cs.simple i * w = w * cs.simple j → c i = c j) (i j : B) :
    ((braidWord M i j).map L).prod = ((braidWord M j i).map L).prod := by
  have hcomm (word : List B) (k : B) : Commute (word.map L).prod (Q k) :=
    Commute.list_prod_left _ _ fun f hf ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hf
      exact commuteOperators cs c compatible l k
  refine extOperators cs c (hcomm _) (hcomm _) ?_
  rw [reducedOperators cs c (cs.isReduced_braidWord i j),
    reducedOperators cs c (cs.isReduced_braidWord j i), cs.wordProd_braidWord_eq]

end Operators
end ParabolicHeckeLocal

namespace ParabolicHeckeLocal

open CoxeterSystem Finsupp

variable {B W R : Type*} [Group W] [CommRing R] {M : CoxeterMatrix B}

private def rel (M : CoxeterMatrix B) (v vi : B → R) (x y : FreeAlgebra R B) : Prop :=
  (∃ i : B,
    x = (FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R B) (v i)) *
      (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R B) (vi i)) ∧ y = 0) ∨
  (∃ i j : B, i ≠ j ∧ M.M i j ≠ 0 ∧
    x = ((braidWord M i j).map (FreeAlgebra.ι R)).prod ∧
    y = ((braidWord M j i).map (FreeAlgebra.ι R)).prod)

private abbrev H (M : CoxeterMatrix B) (v vi : B → R) := RingQuot (rel M v vi)

private def gen (M : CoxeterMatrix B) (v vi : B → R) (i : B) : H M v vi :=
  RingQuot.mkAlgHom R (rel M v vi) (FreeAlgebra.ι R i)

private noncomputable def tw (cs : CoxeterSystem M W) (v vi : B → R) (w : W) : H M v vi :=
  ((Classical.choose (cs.exists_isReduced w)).map (gen M v vi)).prod

private theorem quotientMap_rel {A : Type*} [Ring A] [Algebra R A] (v vi : B → R)
    (f : B → A)
    (quad : ∀ i, (f i - algebraMap R A (v i)) * (f i + algebraMap R A (vi i)) = 0)
    (braid : ∀ i j, i ≠ j → M.M i j ≠ 0 →
      ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod)
    {x y : FreeAlgebra R B} (h : rel M v vi x y) :
    FreeAlgebra.lift R f x = FreeAlgebra.lift R f y := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, hm, rfl, rfl⟩
  · simpa only [map_mul, map_sub, map_add, AlgHom.commutes, FreeAlgebra.lift_ι_apply, map_zero]
      using quad i
  · have hf : ⇑(FreeAlgebra.lift R f) ∘ FreeAlgebra.ι R = f :=
      funext (FreeAlgebra.lift_ι_apply f)
    simpa only [map_list_prod, List.map_map, hf] using braid i j hij hm

private theorem genQuad (v vi : B → R) (i : B) :
    (gen M v vi i - algebraMap R (H M v vi) (v i)) *
      (gen M v vi i + algebraMap R (H M v vi) (vi i)) = 0 := by
  have h : rel M v vi
      ((FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R B) (v i)) *
        (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R B) (vi i))) 0 :=
    Or.inl ⟨i, rfl, rfl⟩
  simpa only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero, gen]
    using RingQuot.mkAlgHom_rel R h

private theorem genBraid (v vi : B → R) (i j : B) :
    ((braidWord M i j).map (gen M v vi)).prod = ((braidWord M j i).map (gen M v vi)).prod := by
  by_cases hij : i = j
  · subst j
    rfl
  by_cases hm : M.M i j = 0
  · have hm' : M.M j i = 0 := (M.symmetric j i).trans hm
    simp [CoxeterSystem.braidWord, CoxeterSystem.alternatingWord, hm, hm']
  · have h : rel M v vi ((braidWord M i j).map (FreeAlgebra.ι R)).prod
        ((braidWord M j i).map (FreeAlgebra.ι R)).prod :=
      Or.inr ⟨i, j, hij, hm, rfl, rfl⟩
    have hgen : ⇑(RingQuot.mkAlgHom R (rel M v vi)) ∘ FreeAlgebra.ι R = gen M v vi := rfl
    simpa only [map_list_prod, List.map_map, hgen] using RingQuot.mkAlgHom_rel R h

private theorem genAdjoin (v vi : B → R) :
    Algebra.adjoin R (Set.range (gen M v vi)) = ⊤ := by
  have h : ⇑(RingQuot.mkAlgHom R (rel M v vi)) ∘ FreeAlgebra.ι R = gen M v vi := rfl
  rw [← h, Set.range_comp, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact eq_top_iff.mpr fun x _ => RingQuot.mkAlgHom_surjective R _ x

private theorem expandQuad {A : Type*} [Ring A] [Algebra R A]
    (x : A) (a b : R) (hab : a * b = 1) :
    (x - algebraMap R A a) * (x + algebraMap R A b) =
      x * x - ((a - b) • x + 1) := by
  rw [sub_mul, mul_add, mul_add, ← map_mul, hab, map_one, (Algebra.commutes b x).symm,
    ← Algebra.smul_def, ← Algebra.smul_def, sub_smul]
  abel

variable (cs : CoxeterSystem M W) (v vi : B → R)

-- Alphabeta Math lem-hh-reduced-word-independence-and-length-multiplication, step 1.1.
-- Matsumoto applies to the actual
-- quotient since the omitted diagonal and infinite-entry braid pairs are tautologies.
private theorem twWord {word : List B} (hword : cs.IsReduced word) :
    tw cs v vi (cs.wordProd word) = (word.map (gen M v vi)).prod := by
  obtain ⟨f, hf, -⟩ := TauCeti.existsUnique_reducedWordLift cs (gen M v vi) (genBraid v vi)
  let chosen := Classical.choose (cs.exists_isReduced (cs.wordProd word))
  have hchosen := Classical.choose_spec (cs.exists_isReduced (cs.wordProd word))
  change cs.IsReduced chosen ∧ cs.wordProd word = cs.wordProd chosen at hchosen
  change (chosen.map (gen M v vi)).prod = _
  rw [← hf chosen hchosen.1, ← hchosen.2, hf word hword]

private theorem twMul {x y : W} (h : cs.length (x * y) = cs.length x + cs.length y) :
    tw cs v vi x * tw cs v vi y = tw cs v vi (x * y) := by
  obtain ⟨word, hword, rfl⟩ := cs.exists_isReduced x
  obtain ⟨tail, htail, rfl⟩ := cs.exists_isReduced y
  have hcat : cs.IsReduced (word ++ tail) := by
    rw [CoxeterSystem.IsReduced, wordProd_append, h, hword.eq, htail.eq, List.length_append]
  rw [← wordProd_append, twWord cs v vi hword, twWord cs v vi htail,
    twWord cs v vi hcat, List.map_append, List.prod_append]

-- Reduced-word multiplication and spanning, steps 2.1, 3.1 and 4.1 of the same proof.
-- Left stability
-- suffices to span, so only the two left multiplication cases are needed here.
private theorem twSpan (unitPair : ∀ i, v i * vi i = 1) :
    Submodule.span R (Set.range (tw cs v vi)) = ⊤ := by
  let K := Submodule.span R (Set.range (tw cs v vi))
  have memTw (w : W) : tw cs v vi w ∈ K := Submodule.subset_span ⟨w, rfl⟩
  have tone : tw cs v vi (1 : W) = 1 := by
    simpa using twWord cs v vi (word := []) (by simp [CoxeterSystem.IsReduced])
  have ascent (i : B) (w : W) (h : ¬cs.IsLeftDescent w i) :
      gen M v vi i * tw cs v vi w = tw cs v vi (cs.simple i * w) := by
    have ts : tw cs v vi (cs.simple i) = gen M v vi i := by
      simpa using twWord cs v vi (word := [i]) (by simp [CoxeterSystem.IsReduced])
    rw [← ts, twMul cs v vi]
    rw [cs.not_isLeftDescent_iff.mp h, length_simple, add_comm]
  have stable (i : B) {x : H M v vi} (hx : x ∈ K) : gen M v vi i * x ∈ K := by
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨w, rfl⟩ := hy
      by_cases h : cs.IsLeftDescent w i
      · have hw : tw cs v vi w = gen M v vi i * tw cs v vi (cs.simple i * w) := by
          rw [ascent i _ (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp h),
            cs.simple_mul_simple_cancel_left]
        have hq := genQuad (M := M) v vi i
        rw [expandQuad _ _ _ (unitPair i), sub_eq_zero] at hq
        have hm : gen M v vi i * tw cs v vi w =
            (v i - vi i) • tw cs v vi w + tw cs v vi (cs.simple i * w) := by
          conv_lhs => rw [hw, ← mul_assoc, hq]
          rw [add_mul, smul_mul_assoc, ← hw, one_mul]
        rw [hm]
        exact K.add_mem (K.smul_mem _ (memTw w)) (memTw _)
      · rw [ascent i w h]
        exact memTw _
    | zero => simp
    | add _ _ _ _ hy hz => simpa only [mul_add] using K.add_mem hy hz
    | smul r _ _ hy => simpa only [mul_smul_comm] using K.smul_mem r hy
  refine eq_top_iff.mpr fun x htop => ?_
  clear htop
  have hx : x ∈ Algebra.adjoin R (Set.range (gen M v vi)) := by simp [genAdjoin]
  have h1 : (1 : H M v vi) ∈ K := tone ▸ memTw 1
  have every : ∀ y ∈ K, x * y ∈ K := by
    induction hx using Algebra.adjoin_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fun _ hy => stable i hy
    | algebraMap r =>
      exact fun y hy => by simpa only [← Algebra.smul_def] using K.smul_mem r hy
    | add a b _ _ ha hb =>
      exact fun y hy => by simpa only [add_mul] using K.add_mem (ha y hy) (hb y hy)
    | mul a b _ _ ha hb =>
      exact fun y hy => by simpa only [mul_assoc] using ha _ (hb y hy)
  simpa only [mul_one] using every 1 h1

-- Alphabeta Math thm-hh-generic-coxeter-hecke-standard-basis, steps 1.1, 2.1 and 3.1.
-- Descend the unequal-parameter left
-- operators through the split quadratic quotient and evaluate at the identity vector.
-- The reviewed Tw chooses a reduced word classically; twWord shows its value agrees
-- with every reduced expression, as required by the portal proof.
private noncomputable def quotientBasis (unitPair : ∀ i, v i * vi i = 1)
    (compatible : ∀ i j w, cs.simple i * w = w * cs.simple j → v i - vi i = v j - vi j) :
    {b : Module.Basis W R (H M v vi) // ∀ w, b w = tw cs v vi w} := by
  let c : B → R := fun i => v i - vi i
  let op : B → Module.End R (W →₀ R) := fun i => cs.heckeLeftMul (c i) i
  have quad (i : B) :
      (op i - algebraMap R _ (v i)) * (op i + algebraMap R _ (vi i)) = 0 := by
    rw [expandQuad (op i) _ _ (unitPair i), sub_eq_zero]
    exact cs.heckeLeftMul_mul_self (c i) i
  let rep : H M v vi →ₐ[R] Module.End R (W →₀ R) :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R op, fun {x y} h =>
      quotientMap_rel (M := M) v vi op quad (fun i j _ _ => braidOperators cs c compatible i j) h⟩
  have repGen : ⇑rep ∘ gen M v vi = op := by
    funext i
    change rep (gen M v vi i) = op i
    rw [gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  let ev : H M v vi →ₗ[R] W →₀ R := LinearMap.applyₗ (single 1 1) ∘ₗ rep.toLinearMap
  have evTw : ⇑ev ∘ tw cs v vi = ⇑(Finsupp.basisSingleOne : Module.Basis W R (W →₀ R)) := by
    funext w
    obtain ⟨word, hword, rfl⟩ := cs.exists_isReduced w
    change rep (tw cs v vi (cs.wordProd word)) (single 1 1) = single (cs.wordProd word) 1
    rw [twWord cs v vi hword, map_list_prod, List.map_map, repGen]
    exact reducedOperators cs c hword
  have hi : LinearIndependent R (tw cs v vi) := by
    apply LinearIndependent.of_comp ev
    rw [evTw]
    exact Finsupp.basisSingleOne.linearIndependent
  exact ⟨Module.Basis.mk hi (twSpan cs v vi unitPair).ge,
    fun w => Module.Basis.mk_apply hi _ w⟩

end ParabolicHeckeLocal

namespace ParabolicHeckeLocal

open CoxeterSystem Finsupp

private theorem mapAlternating {B U : Type*} (f : U → B) (i j : U) (n : Nat) :
    (alternatingWord i j n).map f = alternatingWord (f i) (f j) n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp [alternatingWord, ih]

private theorem respectsInclusion {B U R : Type*} [CommRing R]
    {M : CoxeterMatrix B} {N : CoxeterMatrix U} (f : U → B)
    (hM : ∀ i j, N.M i j = M.M (f i) (f j)) (v vi : B → R)
    (x y : FreeAlgebra R U) (h : rel N (v ∘ f) (vi ∘ f) x y) :
    FreeAlgebra.lift R (gen M v vi ∘ f) x = FreeAlgebra.lift R (gen M v vi ∘ f) y := by
  apply quotientMap_rel (M := N) (v ∘ f) (vi ∘ f) (gen M v vi ∘ f) (fun i => genQuad v vi (f i)) _ h
  intro i j _ _
  have hword (i j : U) : (braidWord N i j).map f = braidWord M (f i) (f j) := by
    change (alternatingWord i j (N.M i j)).map f = alternatingWord (f i) (f j) (M.M (f i) (f j))
    rw [hM]
    exact mapAlternating f i j _
  simpa only [← List.map_map, hword] using genBraid (M := M) v vi (f i) (f j)

private theorem coords {D U W R K A : Type*} [CommRing R]
    [AddCommGroup K] [Module R K] [AddCommGroup A] [Module R A]
    (b : Module.Basis W R A) (k : Module.Basis U R K) (e : D × U ≃ W)
    (f : D → K →ₗ[R] A) (hf : ∀ d u, f d (k u) = b (e (d, u))) (x : A) :
    ∃! cs : D →₀ K, cs.sum (fun d a => f d a) = x := by
  let basisProd := b.reindex e.symm
  let equivalence : A ≃ₗ[R] D →₀ K :=
    basisProd.repr.trans ((Finsupp.curryLinearEquiv R).trans
      (Finsupp.mapRange.linearEquiv k.repr.symm))
  let sum : (D →₀ K) →ₗ[R] A := Finsupp.lsum R f
  have hsum : sum ∘ₗ equivalence.toLinearMap = LinearMap.id := by
    apply basisProd.ext
    rintro ⟨d, u⟩
    have he : equivalence (basisProd (d, u)) = Finsupp.single d (k u) := by
      change Finsupp.mapRange k.repr.symm (map_zero k.repr.symm)
        (basisProd.repr (basisProd (d, u))).curry = _
      rw [Module.Basis.repr_self, Finsupp.curry_single, Finsupp.mapRange_single,
        Module.Basis.repr_symm_single_one]
    change sum (equivalence (basisProd (d, u))) = basisProd (d, u)
    rw [he]
    simpa only [sum, Finsupp.lsum_single, basisProd, Module.Basis.reindex_apply, Equiv.symm_symm]
      using hf d u
  have hval (a : D →₀ K) : a.sum (fun d z => f d z) = equivalence.symm a := by
    have h := LinearMap.congr_fun hsum (equivalence.symm a)
    simpa [sum, Finsupp.lsum_apply] using h
  refine ⟨equivalence x, by exact (hval _).trans (equivalence.symm_apply_apply x), ?_⟩
  intro a ha
  exact equivalence.symm.injective ((hval a).symm.trans
    (ha.trans (equivalence.symm_apply_apply x).symm))

variable {B W R : Type*} [Group W] [CommRing R] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (J : Set B)

private abbrev DR := {d : W // ∀ j : J, cs.length d < cs.length (cs.simple j.val * d)}
private abbrev DL := {d : W // ∀ j : J, cs.length d < cs.length (d * cs.simple j.val)}

-- Alphabeta Math thm-hh-parabolic-hecke-freeness-and-induced-bases, steps 1.2 and 1.3. The multiplication equivalences
-- give the two orientations. Currying performs the two successive basis expansions.
private theorem cosetCoords (v vi : B → R) (K : Subalgebra R (H M v vi))
    (b : Module.Basis W R (H M v vi)) (hb : ∀ w, b w = tw cs v vi w)
    (bk : Module.Basis (cs.parabolic J) R K)
    (hk : ∀ u, (bk u).val = tw cs v vi u.val) :
    (∀ x : H M v vi, ∃! a : DR cs J →₀ K, a.sum (fun d z => z.val * tw cs v vi d.val) = x) ∧
    (∀ x : H M v vi, ∃! a : DL cs J →₀ K, a.sum (fun d z => tw cs v vi d.val * z.val) = x) := by
  let eR : DR cs J ≃ {d : W // ∀ i ∈ J, ¬cs.IsLeftDescent d i} :=
    Equiv.subtypeEquivRight (fun d => by
      constructor
      · intro h i hi hd
        exact (Nat.not_lt_of_ge (Nat.le_of_lt (h ⟨i, hi⟩))) hd
      · intro h j
        exact (cs.not_isLeftDescent_iff.mp (h j.val j.property)).symm ▸ Nat.lt_succ_self _)
  let eL : DL cs J ≃ {d : W // cs.IsMinimalCosetRep J d} :=
    Equiv.subtypeEquivRight (fun d => Iff.trans (by
      constructor
      · intro h i hi hd
        exact (Nat.not_lt_of_ge (Nat.le_of_lt (h ⟨i, hi⟩))) hd
      · intro h j
        exact (cs.not_isRightDescent_iff.mp (h j.val j.property)).symm ▸ Nat.lt_succ_self _)
      cs.isMinimalCosetRep_iff.symm)
  constructor
  · intro x
    let e := (Equiv.prodCongr eR (Equiv.refl (cs.parabolic J))).trans
      ((Equiv.prodComm _ _).trans (cs.parabolicProdEquiv J))
    let f (d : DR cs J) := (LinearMap.mulRight R (tw cs v vi d.val)).comp (Subalgebra.val K).toLinearMap
    refine coords (K := ↥K) b bk e f (fun d u => ?_) x
    change (bk u).val * tw cs v vi d.val = b (e (d, u))
    rw [hk, hb]
    exact twMul cs v vi (cs.length_mul_of_forall_not_isLeftDescent u.property (eR d).property)
  · intro x
    let e := (Equiv.prodCongr eL (Equiv.refl (cs.parabolic J))).trans
      (cs.minimalCosetRepProdParabolicEquiv J)
    let f (d : DL cs J) := (LinearMap.mulLeft R (tw cs v vi d.val)).comp (Subalgebra.val K).toLinearMap
    refine coords (K := ↥K) b bk e f (fun d u => ?_) x
    change tw cs v vi d.val * (bk u).val = b (e (d, u))
    rw [hk, hb]
    exact twMul cs v vi (cs.length_mul_of_isMinimalCosetRep (eL d).property u.property)

-- Steps 1.1 and 2.1 of the portal freeness proof. Build the restricted basis over
-- the ambient ring directly. Its lift injects by matching independent ambient vectors.
private theorem structureCore {N : CoxeterMatrix J} {U : Type*} [Group U]
    (csJ : CoxeterSystem N U) (entry : ∀ i j : J, N.M i j = M.M i.val j.val)
    {C : Type*} (color : B → C)
    (oddColor : ∀ i j, i ≠ j → Odd (M.M i j) → color i = color j)
    (v vi : B → R) (unitPair : ∀ i, v i * vi i = 1)
    (same : ∀ i j, color i = color j → v i - vi i = v j - vi j)
    (embedding : H N (v ∘ Subtype.val) (vi ∘ Subtype.val) →ₐ[R] H M v vi)
    (mapGen : ∀ j : J,
      embedding (gen N (v ∘ Subtype.val) (vi ∘ Subtype.val) j) = gen M v vi j) :
    let K := embedding.range
    (∀ j : J, embedding (gen N (v ∘ Subtype.val) (vi ∘ Subtype.val) j) = gen M v vi j) ∧
    Function.Injective embedding ∧ embedding.range = K ∧
    K = Algebra.adjoin R (Set.range (fun j : J => gen M v vi j.val)) ∧
    K.toSubmodule = Submodule.span R (Set.range (fun u : cs.parabolic J => tw cs v vi u.val)) ∧
    (∃ b : Module.Basis W R (H M v vi), ∀ w : W, b w = tw cs v vi w) ∧
    (∀ word : List B, cs.IsReduced word → tw cs v vi (cs.wordProd word) =
      (word.map (gen M v vi)).prod) ∧
    (∃ b : Module.Basis (cs.parabolic J) R K, ∀ u, (b u).val = tw cs v vi u.val) ∧
    (∀ x : H M v vi, ∃! a : DR cs J →₀ K, a.sum (fun d z => z.val * tw cs v vi d.val) = x) ∧
    (∀ x : H M v vi, ∃! a : DL cs J →₀ K, a.sum (fun d z => tw cs v vi d.val * z.val) = x) := by
  classical
  dsimp only
  let K := embedding.range
  let phi := csJ.parabolicHom cs entry
  have phiInj : Function.Injective phi := csJ.parabolicHom_injective entry
  have phiRange : phi.range = cs.parabolic J := by
    rw [csJ.range_parabolicHom entry]
    congr 1
    exact Subtype.range_coe
  let vJ : J → R := v ∘ Subtype.val
  let viJ : J → R := vi ∘ Subtype.val
  let bj := quotientBasis csJ vJ viJ (fun j => unitPair j.val) fun i j w h => by
    apply same
    apply equalColor csJ (color ∘ Subtype.val) _ h
    intro a b hab ho
    exact oddColor a.val b.val (fun h' => hab (Subtype.ext h')) (entry a b ▸ ho)
  let b := quotientBasis cs v vi unitPair
    (fun i j w h => same i j (equalColor cs color oddColor h))
  have lifted (w : U) : embedding (tw csJ vJ viJ w) = tw cs v vi (phi w) := by
    obtain ⟨word, hword, rfl⟩ := csJ.exists_isReduced w
    have hGen : ⇑embedding ∘ gen N vJ viJ = gen M v vi ∘ Subtype.val := funext mapGen
    change embedding (tw csJ vJ viJ (csJ.wordProd word)) =
      tw cs v vi (csJ.parabolicHom cs entry (csJ.wordProd word))
    rw [twWord csJ vJ viJ hword, csJ.parabolicHom_wordProd entry,
      twWord cs v vi ((csJ.isReduced_map_iff entry).mpr hword),
      map_list_prod, List.map_map, List.map_map, hGen]
  have images : ⇑embedding.toLinearMap ∘ ⇑bj.val = ⇑b.val ∘ ⇑phi := by
    funext w
    change embedding (bj.val w) = b.val (phi w)
    rw [bj.property, b.property, lifted]
  have hi : Function.Injective embedding := by
    apply LinearMap.injective_of_linearIndependent (f := embedding.toLinearMap) bj.val.span_eq
    rw [images]
    exact b.val.linearIndependent.comp phi phiInj
  have adjoined : K = Algebra.adjoin R (Set.range (fun j : J => gen M v vi j.val)) := by
    change embedding.range = _
    have hGen : ⇑embedding ∘ gen N vJ viJ = gen M v vi ∘ Subtype.val := funext mapGen
    rw [← Algebra.map_top, ← genAdjoin (M := N) vJ viJ, AlgHom.map_adjoin,
      ← Set.range_comp, hGen]
    rfl
  let e : U ≃ cs.parabolic J := (Equiv.ofInjective phi phiInj).trans
    (Equiv.subtypeEquivRight (fun w => show w ∈ phi.range ↔ w ∈ cs.parabolic J by rw [phiRange]))
  have he (w : U) : (e w).val = phi w := rfl
  let embedEquiv : H N vJ viJ ≃ₗ[R] K := LinearEquiv.ofInjective embedding.toLinearMap hi
  let bk := (bj.val.map embedEquiv).reindex e
  have hbk (u : cs.parabolic J) : (bk u).val = tw cs v vi u.val := by
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    change embedding (bj.val (e.symm u)) = _
    rw [bj.property, lifted, ← he, e.apply_symm_apply]
  have spanK : K.toSubmodule =
      Submodule.span R (Set.range (fun u : cs.parabolic J => tw cs v vi u.val)) := by
    have h : ⇑(Subalgebra.val K).toLinearMap ∘ ⇑bk = fun u => tw cs v vi u.val := funext hbk
    rw [← h, Set.range_comp, ← Submodule.map_span, bk.span_eq]
    ext x
    change x ∈ K ↔ ∃ y ∈ (⊤ : Submodule R K), (y : H M v vi) = x
    simp
  exact ⟨mapGen, hi, rfl, adjoined, spanK, ⟨b.val, b.property⟩,
    fun _ h => twWord cs v vi h, ⟨bk, hbk⟩, cosetCoords cs J v vi K b.val b.property bk hbk⟩

end ParabolicHeckeLocal

-- The reviewed value uses the quotient of the free left H-module on M.
-- Transport the universal property in steps 2.1–4.1 of Alphabeta Math
-- thm-universal-property-of-module-tensor-products along maps between the quotients.
-- This implements the Definition's left H-action via the existing quotient module.
private theorem parabolicHecke_balancedInduction {R H : Type*}
    [CommRing R] [Ring H] [Algebra R H] (Hj : Subalgebra R H)
    (M : Type*) [AddCommGroup M] [Module Hj M] :
    let F := Finsupp M H
    let single : M → H → F := fun m h => Finsupp.single m h
    let relationsM : Set F := {x |
      (∃ m m' : M, x = single (m + m') 1 - (single m 1 + single m' 1)) ∨
      (∃ (k : Hj) (m : M), x = single m k.val - single (k • m) 1)}
    let K : Submodule H F := Submodule.span H relationsM
    let I := HasQuotient.Quotient F K
    let pure : H → M → I := fun h m => Submodule.mkQ K (single m h)
    (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
    (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
    (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
    (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
    (∀ (A : Type*) [AddCommGroup A] (b : H → M → A),
      (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
      (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
      (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
      ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m) := by
  intro F single relationsM K I pure
  classical
  have mapFirst (h h' : H) (m : M) : pure (h + h') m = pure h m + pure h' m := by
    change K.mkQ (Finsupp.single m (h + h')) = _
    rw [Finsupp.single_add, map_add]
  have act (a h : H) (m : M) : a • pure h m = pure (a * h) m := by
    change a • K.mkQ (Finsupp.single m h) = _
    rw [← map_smul, Finsupp.smul_single]
    rfl
  have mapSecondOne (m m' : M) : pure 1 (m + m') = pure 1 m + pure 1 m' := by
    have hk : single (m + m') 1 - (single m 1 + single m' 1) ∈ K :=
      Submodule.subset_span (Or.inl ⟨m, m', rfl⟩ : _ ∈ relationsM)
    have hz := (Submodule.Quotient.mk_eq_zero K).mpr hk
    change K.mkQ _ = 0 at hz
    rwa [map_sub, map_add, sub_eq_zero] at hz
  have balanceOne (k : Hj) (m : M) : pure k.val m = pure 1 (k • m) := by
    have hk : single m k.val - single (k • m) 1 ∈ K :=
      Submodule.subset_span (Or.inr ⟨k, m, rfl⟩ : _ ∈ relationsM)
    have hz := (Submodule.Quotient.mk_eq_zero K).mpr hk
    change K.mkQ _ = 0 at hz
    rwa [map_sub, sub_eq_zero] at hz
  have mapSecond (h : H) (m m' : M) : pure h (m + m') = pure h m + pure h m' := by
    simpa only [smul_add, act, mul_one] using congrArg (h • ·) (mapSecondOne m m')
  have balance (h : H) (k : Hj) (m : M) : pure (h * k.val) m = pure h (k • m) := by
    simpa only [act, mul_one] using congrArg (h • ·) (balanceOne k m)
  refine ⟨mapFirst, mapSecond, balance, act, ?_⟩
  let rightMul : Hjᵐᵒᵖ →+* AddMonoid.End H :=
    { toFun := fun k => AddMonoidHom.mulRight k.unop.val
      map_zero' := by ext h; change h * 0 = 0; exact mul_zero h
      map_one' := by ext h; change h * 1 = h; exact mul_one h
      map_add' := by intro k l; ext h; change h * (k.unop.val + l.unop.val) = _
                     exact mul_add _ _ _
      map_mul' := by intro k l; ext h; change h * (l.unop.val * k.unop.val) = _
                     exact (mul_assoc _ _ _).symm }
  let rightModule : Module Hjᵐᵒᵖ H := Module.compHom H rightMul
  let FT := Finsupp (H × M) Int
  let gt : H × M → FT := fun p => Finsupp.single p 1
  let KT : AddSubgroup FT := AddSubgroup.closure
    {x | (∃ (h h' : H) (m : M), x = gt (h + h', m) - gt (h, m) - gt (h', m)) ∨
      (∃ (h : H) (m m' : M), x = gt (h, m + m') - gt (h, m) - gt (h, m')) ∨
      (∃ (k : Hj) (h : H) (m : M), x = gt (h * k.val, m) - gt (h, k • m))}
  let T := HasQuotient.Quotient FT KT
  let tau : H × M → T := fun p => QuotientAddGroup.mk' KT (gt p)
  have tensor := BalancedTensorUniversalProperty Hj H M
  dsimp only at tensor
  have tfirst : ∀ h h' m, tau (h + h', m) = tau (h, m) + tau (h', m) := tensor.1.1
  have tsecond : ∀ h m m', tau (h, m + m') = tau (h, m) + tau (h, m') := tensor.1.2.1
  have tbal : ∀ k : Hj, ∀ h m, tau (h * k.val, m) = tau (h, k • m) := tensor.1.2.2
  let onCoeff (m : M) : H →+ T :=
    AddMonoidHom.mk' (fun h => tau (h, m)) (fun h h' => tfirst h h' m)
  let toTensorFree : F →+ T := Finsupp.liftAddHom onCoeff
  have toSingle (h : H) (m : M) : toTensorFree (single m h) = tau (h, m) := by
    change (Finsupp.liftAddHom onCoeff) (Finsupp.single m h) = _
    rw [Finsupp.liftAddHom_apply]
    exact Finsupp.sum_single_index (h := fun x => ⇑(onCoeff x)) (map_zero (onCoeff m))
  have smulSingle (a h : H) (m : M) : a • single m h = single m (a * h) :=
    Finsupp.smul_single a m h
  have kill : K.toAddSubgroup ≤ toTensorFree.ker := by
    intro x hx
    change x ∈ K at hx
    suffices ∀ a : H, toTensorFree (a • x) = 0 by simpa using this 1
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      intro a
      rcases hm with ⟨m, m', rfl⟩ | ⟨k, m, rfl⟩
      · simp only [smul_sub, smul_add, smulSingle, mul_one, map_sub, map_add]
        rw [toSingle, toSingle, toSingle, tsecond, sub_self]
      · simp only [smul_sub, smulSingle, mul_one, map_sub]
        rw [toSingle, toSingle, tbal, sub_self]
    | zero => intro a; rw [smul_zero, map_zero]
    | add x y hx hy ihx ihy => intro a; rw [smul_add, map_add, ihx, ihy, add_zero]
    | smul b x hx ih => intro a; rw [smul_smul]; exact ih (a * b)
  let toTensor : I →+ T := QuotientAddGroup.lift K.toAddSubgroup toTensorFree kill
  have toPure (h : H) (m : M) : toTensor (pure h m) = tau (h, m) := toSingle h m
  obtain ⟨fromTensor, fromPure, -⟩ := (tensor.2 I).1
    ⟨fun p => pure p.1 p.2, mapFirst, mapSecond, fun k h m => balance h k m⟩
  change ∀ h m, fromTensor (tau (h, m)) = pure h m at fromPure
  have onto : Function.Surjective fromTensor := by
    intro y
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨ua, hua⟩ := ha
      obtain ⟨ub, hub⟩ := hb
      exact ⟨ua + ub, by rw [map_add, map_add, hua, hub]⟩
    | single m h => exact ⟨tau (h, m), fromPure h m⟩
  intro A instA b bfirst bsecond bbal
  have target : ∃! lift : T →+ A, ∀ h m, lift (tau (h, m)) = b h m :=
    ((BalancedTensorUniversalProperty Hj H M).2 A).1
      ⟨fun p => b p.1 p.2, bfirst, bsecond, fun k h m => bbal h k m⟩
  obtain ⟨lift, liftPure, unique⟩ := target
  refine ⟨lift.comp toTensor, fun h m => ?_, ?_⟩
  · change lift (toTensor (pure h m)) = _
    rw [toPure, liftPure]
  · intro other hother
    apply AddMonoidHom.ext
    intro y
    obtain ⟨z, rfl⟩ := onto y
    have h₁ : other.comp fromTensor = lift := unique _ (fun h m => by
      change other (fromTensor (tau (h, m))) = _
      rw [fromPure, hother])
    have h₂ : (lift.comp toTensor).comp fromTensor = lift := unique _ (fun h m => by
      change lift (toTensor (fromTensor (tau (h, m)))) = _
      rw [fromPure, toPure, liftPure])
    exact DFunLike.congr_fun (h₁.trans h₂.symm) z

private theorem parabolicHecke_respectsRelations : (
∀ (S : Type _) [Finite S] (matrix : CoxeterMatrix S) (J : Set S),
  let oddClasses := Relation.EqvGen.setoid
    (fun i j : S => i ≠ j ∧ Odd (CoxeterMatrix.M matrix i j))
  let components := Quotient oddClasses
  let R := AddMonoidAlgebra Int (Finsupp components Int)
  let exponent := fun i : S => Finsupp.single (Quotient.mk oddClasses i) (1 : Int)
  let v := fun i : S => (AddMonoidAlgebra.single (exponent i) (1 : Int) : R)
  let vInv := fun i : S => (AddMonoidAlgebra.single (-exponent i) (1 : Int) : R)
  let relations := fun (U : Type _) (matrixU : CoxeterMatrix U) (index : U → S)
      (x y : FreeAlgebra R U) =>
    (∃ i : U,
      x = (FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R U) (v (index i))) *
        (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R U) (vInv (index i))) ∧ y = 0) ∨
    (∃ i j : U, i ≠ j ∧ CoxeterMatrix.M matrixU i j ≠ 0 ∧
      x = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU i j)) ∧
      y = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU j i)))
  let rel := relations S matrix (id : S → S)
  let H := RingQuot rel
  let T : S → H := fun i => RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i)
  let W := CoxeterMatrix.Group matrix
  let cs := CoxeterMatrix.toCoxeterSystem matrix
  let _WJ := CoxeterSystem.parabolic cs J
  let _Tw : W → H := fun w =>
    List.prod (List.map T (Classical.choose (CoxeterSystem.exists_isReduced cs w)))
  let JType := {j : S // j ∈ J}
  let matrixJ : CoxeterMatrix JType :=
    { M := Matrix.of (fun i j : JType => CoxeterMatrix.M matrix i.val j.val)
      isSymm := Matrix.IsSymm.submatrix (CoxeterMatrix.isSymm matrix) Subtype.val
      diagonal := fun i => CoxeterMatrix.diagonal matrix i.val
      off_diagonal := fun i j h =>
        CoxeterMatrix.off_diagonal matrix i.val j.val (fun e => h (Subtype.ext e)) }
  let relJ : FreeAlgebra R JType → FreeAlgebra R JType → Prop :=
    relations JType matrixJ (fun j : JType => j.val)
  ∀ x y : FreeAlgebra R JType, relJ x y →
    FreeAlgebra.lift R (fun j : JType => T j.val) x =
      FreeAlgebra.lift R (fun j : JType => T j.val) y) := by
  intro S finiteS matrix J oddClasses components R exponent v vInv relations rel H T W cs WJ Tw
    JType matrixJ relJ
  exact ParabolicHeckeLocal.respectsInclusion (M := matrix) (N := matrixJ)
    Subtype.val (fun _ _ => rfl) v vInv

private theorem parabolicHecke_structure : (
∀ (S : Type _) [Finite S] (matrix : CoxeterMatrix S) (J : Set S),
  let oddClasses := Relation.EqvGen.setoid
    (fun i j : S => i ≠ j ∧ Odd (CoxeterMatrix.M matrix i j))
  let components := Quotient oddClasses
  let R := AddMonoidAlgebra Int (Finsupp components Int)
  let exponent := fun i : S => Finsupp.single (Quotient.mk oddClasses i) (1 : Int)
  let v := fun i : S => (AddMonoidAlgebra.single (exponent i) (1 : Int) : R)
  let vInv := fun i : S => (AddMonoidAlgebra.single (-exponent i) (1 : Int) : R)
  let relations := fun (U : Type _) (matrixU : CoxeterMatrix U) (index : U → S)
      (x y : FreeAlgebra R U) =>
    (∃ i : U,
      x = (FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R U) (v (index i))) *
        (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R U) (vInv (index i))) ∧ y = 0) ∨
    (∃ i j : U, i ≠ j ∧ CoxeterMatrix.M matrixU i j ≠ 0 ∧
      x = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU i j)) ∧
      y = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU j i)))
  let rel := relations S matrix (id : S → S)
  let H := RingQuot rel
  let T : S → H := fun i => RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i)
  let W := CoxeterMatrix.Group matrix
  let cs := CoxeterMatrix.toCoxeterSystem matrix
  let WJ := CoxeterSystem.parabolic cs J
  let Tw : W → H := fun w =>
    List.prod (List.map T (Classical.choose (CoxeterSystem.exists_isReduced cs w)))
  let JType := {j : S // j ∈ J}
  let matrixJ : CoxeterMatrix JType :=
    { M := Matrix.of (fun i j : JType => CoxeterMatrix.M matrix i.val j.val)
      isSymm := Matrix.IsSymm.submatrix (CoxeterMatrix.isSymm matrix) Subtype.val
      diagonal := fun i => CoxeterMatrix.diagonal matrix i.val
      off_diagonal := fun i j h =>
        CoxeterMatrix.off_diagonal matrix i.val j.val (fun e => h (Subtype.ext e)) }
  let relJ : FreeAlgebra R JType → FreeAlgebra R JType → Prop :=
    relations JType matrixJ (fun j : JType => j.val)
  let Hrestricted := RingQuot relJ
  let Trestricted : JType → Hrestricted := fun j =>
    RingQuot.mkAlgHom R relJ (FreeAlgebra.ι R j)
  let generators : Set H := Set.range (fun j : JType => T j.val)
  let parabolicBasisVectors : Set H := Set.range (fun u : WJ => Tw u.val)
  let DR := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (CoxeterSystem.simple cs j.val * d)}
  let DL := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (d * CoxeterSystem.simple cs j.val)}
  ∀ (embedding : Hrestricted →ₐ[R] H)
    (_ : ∀ j : JType, embedding (Trestricted j) = T j.val),
  let Hj := embedding.range
  (
      (∀ j : JType, embedding (Trestricted j) = T j.val) ∧
      Function.Injective embedding ∧
      AlgHom.range embedding = Hj ∧
      Hj = Algebra.adjoin R generators ∧
      Subalgebra.toSubmodule Hj = Submodule.span R parabolicBasisVectors ∧
      (∃ basis : Module.Basis W R H, ∀ w : W, basis w = Tw w) ∧
      (∀ word : List S, CoxeterSystem.IsReduced cs word →
        Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
      (∃ basis : Module.Basis WJ R Hj, ∀ u : WJ, (basis u).val = Tw u.val) ∧
      (∀ x : H, ∃! coefficients : Finsupp DR Hj,
        Finsupp.sum coefficients (fun d k => k.val * Tw d.val) = x) ∧
      (∀ x : H, ∃! coefficients : Finsupp DL Hj,
        Finsupp.sum coefficients (fun d k => Tw d.val * k.val) = x)
    )) := by
  intro S finiteS matrix J oddClasses components R exponent v vInv relations rel H T W cs WJ Tw
    JType matrixJ relJ Hrestricted Trestricted generators parabolicBasisVectors DR DL embedding mapGen Hj
  have unitPair (i : S) : v i * vInv i = 1 := by
    change AddMonoidAlgebra.single (exponent i) (1 : Int) *
      AddMonoidAlgebra.single (-exponent i) 1 = 1
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
    rfl
  have oddColor (i j : S) (hne : i ≠ j) (hodd : Odd (matrix.M i j)) :
      Quotient.mk oddClasses i = Quotient.mk oddClasses j :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨hne, hodd⟩)
  have same (i j : S) (h : Quotient.mk oddClasses i = Quotient.mk oddClasses j) :
      v i - vInv i = v j - vInv j := by
    have he : exponent i = exponent j := by
      change Finsupp.single (Quotient.mk oddClasses i) (1 : Int) =
        Finsupp.single (Quotient.mk oddClasses j) 1
      rw [h]
    change AddMonoidAlgebra.single (exponent i) (1 : Int) -
      AddMonoidAlgebra.single (-exponent i) 1 =
      AddMonoidAlgebra.single (exponent j) 1 - AddMonoidAlgebra.single (-exponent j) 1
    rw [he]
  exact ParabolicHeckeLocal.structureCore cs J matrixJ.toCoxeterSystem (fun _ _ => rfl)
    (Quotient.mk oddClasses) oddColor v vInv unitPair same embedding mapGen

noncomputable def ParabolicHeckeSubalgebra : (
∀ (S : Type _) [Finite S] (matrix : CoxeterMatrix S) (J : Set S),
  let oddClasses := Relation.EqvGen.setoid
    (fun i j : S => i ≠ j ∧ Odd (CoxeterMatrix.M matrix i j))
  let components := Quotient oddClasses
  let R := AddMonoidAlgebra Int (Finsupp components Int)
  let exponent := fun i : S => Finsupp.single (Quotient.mk oddClasses i) (1 : Int)
  let v := fun i : S => (AddMonoidAlgebra.single (exponent i) (1 : Int) : R)
  let vInv := fun i : S => (AddMonoidAlgebra.single (-exponent i) (1 : Int) : R)
  let relations := fun (U : Type _) (matrixU : CoxeterMatrix U) (index : U → S)
      (x y : FreeAlgebra R U) =>
    (∃ i : U,
      x = (FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R U) (v (index i))) *
        (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R U) (vInv (index i))) ∧ y = 0) ∨
    (∃ i j : U, i ≠ j ∧ CoxeterMatrix.M matrixU i j ≠ 0 ∧
      x = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU i j)) ∧
      y = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU j i)))
  let rel := relations S matrix (id : S → S)
  let H := RingQuot rel
  let T : S → H := fun i => RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i)
  let W := CoxeterMatrix.Group matrix
  let cs := CoxeterMatrix.toCoxeterSystem matrix
  let WJ := CoxeterSystem.parabolic cs J
  let Tw : W → H := fun w =>
    List.prod (List.map T (Classical.choose (CoxeterSystem.exists_isReduced cs w)))
  let JType := {j : S // j ∈ J}
  let matrixJ : CoxeterMatrix JType :=
    { M := Matrix.of (fun i j : JType => CoxeterMatrix.M matrix i.val j.val)
      isSymm := Matrix.IsSymm.submatrix (CoxeterMatrix.isSymm matrix) Subtype.val
      diagonal := fun i => CoxeterMatrix.diagonal matrix i.val
      off_diagonal := fun i j h =>
        CoxeterMatrix.off_diagonal matrix i.val j.val (fun e => h (Subtype.ext e)) }
  let relJ : FreeAlgebra R JType → FreeAlgebra R JType → Prop :=
    relations JType matrixJ (fun j : JType => j.val)
  let Hrestricted := RingQuot relJ
  let Trestricted : JType → Hrestricted := fun j =>
    RingQuot.mkAlgHom R relJ (FreeAlgebra.ι R j)
  let generators : Set H := Set.range (fun j : JType => T j.val)
  let parabolicBasisVectors : Set H := Set.range (fun u : WJ => Tw u.val)
  let DR := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (CoxeterSystem.simple cs j.val * d)}
  let DL := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (d * CoxeterSystem.simple cs j.val)}
  Σ Hj : Subalgebra R H, Σ embedding : Hrestricted →ₐ[R] H,
    PProd
    (
      (∀ j : JType, embedding (Trestricted j) = T j.val) ∧
      Function.Injective embedding ∧
      AlgHom.range embedding = Hj ∧
      Hj = Algebra.adjoin R generators ∧
      Subalgebra.toSubmodule Hj = Submodule.span R parabolicBasisVectors ∧
      (∃ basis : Module.Basis W R H, ∀ w : W, basis w = Tw w) ∧
      (∀ word : List S, CoxeterSystem.IsReduced cs word →
        Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
      (∃ basis : Module.Basis WJ R Hj, ∀ u : WJ, (basis u).val = Tw u.val) ∧
      (∀ x : H, ∃! coefficients : Finsupp DR Hj,
        Finsupp.sum coefficients (fun d k => k.val * Tw d.val) = x) ∧
      (∀ x : H, ∃! coefficients : Finsupp DL Hj,
        Finsupp.sum coefficients (fun d k => Tw d.val * k.val) = x)
    )
    ((∀ (M : Type _) [AddCommGroup M] [Module Hj M],
        Σ I : Type _, Σ addI : AddCommGroup I,
          letI : AddCommGroup I := addI
          Σ actI : Module H I,
            letI : Module H I := actI
            { pure : H → M → I //
              (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
              (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
              (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
              (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
              (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
                (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
                (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
                (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
                ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m) }) ×
     (∀ (N : Type _) [AddCommGroup N] [Module H N],
        letI : Module R N := Module.compHom N (algebraMap R H)
        Σ actN : Module Hj N,
          letI : Module Hj N := actN
          PLift ((∀ (k : Hj) (n : N), k • n = k.val • n) ∧
            (∀ (r : R) (n : N), (algebraMap R Hj r) • n = r • n))))
) :=
(by
  intro S finiteS matrix J oddClasses components R exponent v vInv relations rel H T W cs WJ Tw
    JType matrixJ relJ Hrestricted Trestricted generators parabolicBasisVectors DR DL
  classical
  let induction : ∀ {R H : Type _} [CommRing R] [Ring H] [Algebra R H]
      (Hj : Subalgebra R H),
      ∀ (M : Type _) [AddCommGroup M] [Module Hj M],
        Σ I : Type _, Σ addI : AddCommGroup I,
          letI : AddCommGroup I := addI
          Σ actI : Module H I,
            letI : Module H I := actI
            { pure : H → M → I //
              (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
              (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
              (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
              (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
              (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
                (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
                (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
                (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
                ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m) } := by
    intro R H ringR ringH alg Hj M addM modM
    let F := Finsupp M H
    let single : M → H → F := fun m h => Finsupp.single m h
    let relationsM : Set F := {x |
      (∃ m m' : M, x = single (m + m') 1 - (single m 1 + single m' 1)) ∨
      (∃ (k : Hj) (m : M), x = single m k.val - single (k • m) 1)}
    let K : Submodule H F := Submodule.span H relationsM
    let I := HasQuotient.Quotient F K
    let pure : H → M → I := fun h m => Submodule.mkQ K (single m h)
    refine ⟨I, inferInstance, inferInstance, pure, ?_⟩
    exact show (
      (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
      (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
      (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
      (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
      (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
        (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
        (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
        (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
        ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m)
    ) from parabolicHecke_balancedInduction Hj M
  let restriction : ∀ {R H : Type _} [CommRing R] [Ring H] [Algebra R H]
      (Hj : Subalgebra R H),
      ∀ (N : Type _) [AddCommGroup N] [Module H N],
        letI : Module R N := Module.compHom N (algebraMap R H)
        Σ actN : Module Hj N,
          letI : Module Hj N := actN
          PLift ((∀ (k : Hj) (n : N), k • n = k.val • n) ∧
            (∀ (r : R) (n : N), (algebraMap R Hj r) • n = r • n)) := by
    intro R H ringR ringH alg Hj N addN modN
    letI : Module Hj N := Module.compHom N (AlgHom.toRingHom (Subalgebra.val Hj))
    exact ⟨inferInstance, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  let onFree : FreeAlgebra R JType →ₐ[R] H :=
    FreeAlgebra.lift R (fun j : JType => T j.val)
  let respects : ∀ x y : FreeAlgebra R JType, relJ x y → onFree x = onFree y :=
    show ∀ x y : FreeAlgebra R JType, relJ x y → onFree x = onFree y from
      parabolicHecke_respectsRelations S matrix J
  let embedding : Hrestricted →ₐ[R] H :=
    RingQuot.liftAlgHom R ⟨onFree, fun {x y} h => respects x y h⟩
  let mapGenerators : ∀ j : JType, embedding (Trestricted j) = T j.val := by
    intro j
    calc
      embedding (Trestricted j) = onFree (FreeAlgebra.ι R j) :=
        RingQuot.liftAlgHom_mkAlgHom_apply R onFree (fun {x y} h => respects x y h)
          (FreeAlgebra.ι R j)
      _ = T j.val := FreeAlgebra.lift_ι_apply (fun k : JType => T k.val) j
  let Hj := AlgHom.range embedding
  let structureProof := show (
      (∀ j : JType, embedding (Trestricted j) = T j.val) ∧
      Function.Injective embedding ∧
      AlgHom.range embedding = Hj ∧
      Hj = Algebra.adjoin R generators ∧
      Subalgebra.toSubmodule Hj = Submodule.span R parabolicBasisVectors ∧
      (∃ basis : Module.Basis W R H, ∀ w : W, basis w = Tw w) ∧
      (∀ word : List S, CoxeterSystem.IsReduced cs word →
        Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
      (∃ basis : Module.Basis WJ R Hj, ∀ u : WJ, (basis u).val = Tw u.val) ∧
      (∀ x : H, ∃! coefficients : Finsupp DR Hj,
        Finsupp.sum coefficients (fun d k => k.val * Tw d.val) = x) ∧
      (∀ x : H, ∃! coefficients : Finsupp DL Hj,
        Finsupp.sum coefficients (fun d k => Tw d.val * k.val) = x)
    ) from @parabolicHecke_structure S finiteS matrix J embedding mapGenerators
  refine ⟨Hj, embedding, PProd.mk ?_ (Prod.mk ?_ ?_)⟩
  · exact structureProof
  · exact induction (R := R) (H := H) Hj
  · exact restriction (R := R) (H := H) Hj)
