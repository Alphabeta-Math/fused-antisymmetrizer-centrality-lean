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
