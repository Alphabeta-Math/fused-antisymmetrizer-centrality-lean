import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.FusedAntisymmetrizerIdentification
import FusedCentrality.HeckeStandardBasisMultiplication

set_option maxHeartbeats 2000000

namespace InverseLiftFiltration

open TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] (q : Units R) (m : Nat)

private noncomputable def shorterSpan (bound : Nat) : Submodule R (TauCeti.TypeAHeckeAlgebra R q m) :=
  Submodule.span R (Tw q (TauCeti.permCoxeterSystem m) ''
    {w | (TauCeti.permCoxeterSystem m).length w < bound})

private theorem mul_generator {bound : Nat} (i : Fin (m - 1))
    {x : TauCeti.TypeAHeckeAlgebra R q m} (hx : x ∈ shorterSpan q m bound) :
    x * T q i ∈ shorterSpan q m (bound + 1) := by
  let cs := TauCeti.permCoxeterSystem m
  change x ∈ Submodule.span R (Tw q cs '' {w | cs.length w < bound}) at hx
  -- The scheduled basis endpoint includes Eq. (2) with block hypotheses.
  -- Its native suppliers apply to the symbolic rank m used here. We use
  -- the right-hand rules from Alphabeta Math's
  -- reduced-word proof steps 2.1 (ascent) and 3.1 (descent).
  -- The native rules take right-descent hypotheses. In either case each
  -- output index has length at most one more than the input index.
  -- Span induction gives the length-bounded version of the distribution
  -- over finite linear combinations in step 4.1.
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    change cs.length w < bound at hw
    have hws : cs.length (w * cs.simple i) < bound + 1 := by
      rcases cs.length_mul_simple w i with h | h <;> omega
    have lift_mem (v : Equiv.Perm (Fin m)) (hv : cs.length v < bound + 1) :
        Tw q cs v ∈ shorterSpan q m (bound + 1) :=
      Submodule.subset_span ⟨v, hv, rfl⟩
    by_cases hd : cs.IsRightDescent w i
    · rw [Tw_mul_T_of_isRightDescent cs hd]
      exact (shorterSpan q m (bound + 1)).add_mem
        ((shorterSpan q m (bound + 1)).smul_mem _ (lift_mem w (by omega)))
        (lift_mem _ hws)
    · rw [Tw_mul_T_of_not_isRightDescent cs hd]
      exact lift_mem _ hws
  | zero =>
    rw [zero_mul]
    exact (shorterSpan q m (bound + 1)).zero_mem
  | add y z _ _ hy hz =>
    rw [add_mul]
    exact (shorterSpan q m (bound + 1)).add_mem hy hz
  | smul a y _ hy =>
    rw [smul_mul_assoc]
    exact (shorterSpan q m (bound + 1)).smul_mem a hy

private theorem inverse_word (word : List (Fin (m - 1))) :
    (word.map (fun i => (↑(unitT q i)⁻¹ : TauCeti.TypeAHeckeAlgebra R q m))).prod ∈
        shorterSpan q m (word.length + 1) ∧
      (word.map (fun i => (↑(unitT q i)⁻¹ : TauCeti.TypeAHeckeAlgebra R q m))).prod -
          (word.map (T q)).prod ∈ shorterSpan q m word.length := by
  let H := TauCeti.TypeAHeckeAlgebra R q m
  let cs := TauCeti.permCoxeterSystem m
  let invT (i : Fin (m - 1)) : H := ↑(unitT q i)⁻¹
  let correction : R := (q : R) - ↑q⁻¹
  change (word.map invT).prod ∈ shorterSpan q m (word.length + 1) ∧
    (word.map invT).prod - (word.map (T q)).prod ∈ shorterSpan q m word.length
  -- For §4, Lemma 4.2, telescope along the reversed word. Appending a
  -- generator either raises the bound of an existing error by at most one
  -- or introduces a scalar multiple of the shorter prefix. This gives
  -- the manuscript's omitted-factor bound without enumerating subwords.
  induction word using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, sub_self]
    refine ⟨?_, (shorterSpan q m 0).zero_mem⟩
    have h : Tw q cs (1 : Equiv.Perm (Fin m)) ∈ shorterSpan q m (0 + 1) :=
      Submodule.subset_span ⟨1, by simp, rfl⟩
    simpa only [Tw_one] using h
  | append_singleton initial i ih =>
    obtain ⟨hprefix, hdiff⟩ := ih
    simp only [List.length_append, List.length_singleton, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton]
    let x : H := (initial.map invT).prod
    let y : H := (initial.map (T q)).prod
    -- Alphabeta Math's proof of bar and reversal, step 1.2, gives the
    -- inverse formula from the quadratic relation. Its unit-parameter
    -- hypothesis holds here with the common parameter q.
    -- https://alphabetamath.cc/item/lem-hh-hecke-anti-involution-bar-and-normalization
    have inv_eq : x * invT i = x * T q i - correction • x := by
      rw [show invT i = T q i - algebraMap R H correction from val_inv_unitT (q := q) i,
        mul_sub, ← Algebra.commutes, ← Algebra.smul_def]
    have hx : x ∈ shorterSpan q m (initial.length + 1 + 1) :=
      Submodule.span_mono (Set.image_mono (fun _ hw => Nat.lt_succ_of_lt hw)) hprefix
    refine ⟨?_, ?_⟩
    · rw [show (initial.map invT).prod = x from rfl, inv_eq]
      exact (shorterSpan q m (initial.length + 1 + 1)).sub_mem
        (mul_generator q m i hprefix) ((shorterSpan q m _).smul_mem correction hx)
    · change x * invT i - y * T q i ∈ shorterSpan q m (initial.length + 1)
      have diff_eq : x * invT i - y * T q i =
          (x - y) * T q i - correction • x := by
        rw [inv_eq, sub_mul, sub_right_comm]
      rw [diff_eq]
      exact (shorterSpan q m (initial.length + 1)).sub_mem
        (mul_generator q m i hdiff) ((shorterSpan q m _).smul_mem correction hprefix)

end InverseLiftFiltration

theorem InverseLiftLengthTriangularity : (
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let W := Equiv.Perm (Fin m)
    let cs := TauCeti.permCoxeterSystem m
    let length := CoxeterSystem.length cs
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
    ∀ gamma : W,
      (∀ (x : Fin m) (hx : Fin.val x < r), gamma x = first ⟨Fin.val x, hx⟩) →
      StrictMonoOn gamma {x : Fin m | r ≤ Fin.val x} →
      let Gamma : Units H :=
        IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
      (↑(Gamma⁻¹) : H) - Tw (gamma⁻¹) ∈
        Submodule.span R (Tw '' {v : W | length v < length gamma})
) :=
(by
  intro R _ q N r _ k _ m qInteger QP _ H W cs length Tw first gamma _ _ Gamma
  classical
  -- The scheduled fused identification gives the manuscript's braid
  -- interpretation of Γ. Its defining value Tw gamma suffices for the
  -- calculation, so the proof works for any permutation and any unit q.
  obtain ⟨word, hred, hgamma⟩ := cs.exists_isReduced gamma
  let U := TauCeti.TypeAHeckeAlgebra.unitT (R := R) (n := m) q
  let T := TauCeti.TypeAHeckeAlgebra.T (R := R) (n := m) q
  let invT (i : Fin (m - 1)) : H := ↑(U i)⁻¹
  -- Reduced-word proof step 1.1 identifies the positive generator product
  -- once reducedness is established. Reverse the reduced word explicitly
  -- to obtain the positive lift of gamma⁻¹.
  -- https://alphabetamath.cc/item/lem-hh-reduced-word-independence-and-length-multiplication
  have hPositive : Tw (gamma⁻¹) = (word.reverse.map T).prod := by
    rw [hgamma, ← cs.wordProd_reverse]
    exact TauCeti.TypeAHeckeAlgebra.Tw_wordProd (q := q) cs hred.reverse
  have coe_prod (units : List Hˣ) :
      (↑units.prod : H) = (units.map (fun u : Hˣ => (u : H))).prod :=
    map_list_prod (Units.coeHom H) units
  have hUnit : Gamma = (word.map U).prod := by
    apply Units.ext
    change TauCeti.TypeAHeckeAlgebra.Tw q cs gamma = (↑((word.map U).prod) : H)
    rw [hgamma, TauCeti.TypeAHeckeAlgebra.Tw_wordProd (q := q) cs hred]
    rw [coe_prod]
    simp only [List.map_map, Function.comp_def, U, TauCeti.TypeAHeckeAlgebra.val_unitT]
  have hInverse : (↑(Gamma⁻¹) : H) = (word.reverse.map invT).prod := by
    rw [hUnit, List.prod_inv_reverse, coe_prod]
    simp only [List.map_reverse, List.map_map, Function.comp_def, invT]
  have hlength : length gamma = word.reverse.length := by
    rw [hgamma, List.length_reverse]
    exact hred.eq
  -- The empty word is covered by the zero difference in the induction base.
  -- Double-coset minimality and collision cancellation are used downstream.
  rw [hInverse, hPositive, hlength]
  exact (InverseLiftFiltration.inverse_word q m word.reverse).2)

#print axioms InverseLiftLengthTriangularity
