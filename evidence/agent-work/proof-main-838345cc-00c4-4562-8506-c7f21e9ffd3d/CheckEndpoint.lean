import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.FullCentrality
import FusedCentrality.TypedHeckeCurlEvaluation
import FusedCentrality.ExactParabolicCompression
import FusedCentrality.BlockParameterUnits

set_option maxHeartbeats 2000000

theorem EvaluatedStackedMapCommutation : (
∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let samePart : Fin m → Fin m → Prop :=
        fun x y => (Fin.val x < r ↔ Fin.val y < r)
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let J : Set (Fin (m - 1)) :=
        {i | samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let isRepresentative := CoxeterSystem.IsMinimalCosetRep cs J
      letI : DecidablePred isRepresentative := Classical.decPred isRepresentative
      let DJ := Finset.filter isRepresentative (Finset.univ : Finset W)
      let Z : H := Finset.sum DJ (fun d => Tw d * a * Tw (d⁻¹))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units H := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
      let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let Rmul := LinearMap.mulRight H
      let eZe := e * Z * e
      ∀ y ∈ Set.range (fun h : H => e * h * e),
        LinearMap.comp (Rmul y) (Rmul X) =
          Ring.inverse beta • LinearMap.comp (Rmul y) (Rmul eZe) ∧
        Ring.inverse beta • LinearMap.comp (Rmul y) (Rmul eZe) =
          Ring.inverse beta • LinearMap.comp (Rmul eZe) (Rmul y) ∧
        Ring.inverse beta • LinearMap.comp (Rmul eZe) (Rmul y) =
          LinearMap.comp (Rmul X) (Rmul y)
) :=
(by
  intro R _ q N r hr k hk m qInteger QP hQP H W cs length Tw coordinates P e
    samePart I J a isRepresentative DJ Z b word Gamma X beta Rmul eZe y hy
  -- Alphabeta Math, “Full quantum relative-norm proof,” Step 1 and
  -- manuscript Eq. (7). Identify the evaluated Hecke curl on the regular
  -- boundary using its typed cap, coupon and cup. Evaluation at 1 gives Z.
  -- https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/0422f3ae0d0ad5a05c92007cda95fd936e387131/evidence/exploration/quantum-norm.md
  obtain ⟨_, _, _, _, _, _, cup, coupon, cap, _, _, _, _, _, _, hCurl⟩ :=
    TypedHeckeCurlEvaluation R q N hr k hk hQP
  have hCurlApply (v : H) : cap (coupon (cup v)) = Rmul Z v :=
    DFunLike.congr_fun hCurl v
  let curlLabel : H := cap (coupon (cup (1 : H)))
  have hCurlLabel : curlLabel = Z := (hCurlApply 1).trans (one_mul Z)

  -- Steps 2–4 enter via Proposition 5.1. The compression uses the
  -- positive reversed lift in the norm and the algebra inverse in X.
  -- The factors of β are units by the given block denominator hypothesis.
  have hCompression : e * Z * e = beta • X :=
    ExactParabolicCompression R q N hr k hk hQP
  have hBeta : IsUnit beta :=
    IsUnit.prod_univ_iff.mpr (BlockParameterUnits R q N hr k hk hQP).2.1
  have hX : X = Ring.inverse beta • eZe := calc
    X = Ring.inverse beta • (beta • X) := by
      rw [smul_smul, Ring.inverse_mul_cancel beta hBeta, one_smul]
    _ = Ring.inverse beta • (e * curlLabel * e) := by rw [hCurlLabel, hCompression]
    _ = Ring.inverse beta • eZe := by rw [hCurlLabel]

  -- Step 4 proves corner centrality by first commuting the compressed norm.
  -- FullCentrality has already proved the resulting commutation of X in
  -- the idempotent corner. Transport it to the ambient algebra using the
  -- supplied range witness, then identify the two normalized stacks via X.
  -- In Crampé–Poulain d'Andecy, arXiv:2001.11372v1, the proof of
  -- Proposition 9.5(1) calls a generator of a one-dimensional semisimple
  -- ideal an idempotent. In C[S₂], (1 - s)² = 2(1 - s). The generator
  -- requires scalar normalization. Use the proved corner and the unit β.
  -- https://arxiv.org/abs/2001.11372v1
  obtain ⟨he, x, hx, hxCentral⟩ := FullCentrality R q N hr k hk hQP
  let yCorner : IsIdempotentElem.Corner he := ⟨y, hy⟩
  have hXY : X * y = y * X := by
    have h := congrArg Subtype.val (Semigroup.mem_center_iff.mp hxCentral yCorner)
    change y * (x.val : H) = (x.val : H) * y at h
    rw [hx] at h
    exact h.symm

  -- Section 5 stacks from bottom to top. On a regular input v the maps
  -- send v to (v * lowerLabel) * upperLabel. The scalar action is the
  -- original coefficient-ring action on the H-linear maps.
  have first :
      LinearMap.comp (Rmul y) (Rmul X) =
        Ring.inverse beta • LinearMap.comp (Rmul y) (Rmul eZe) := by
    apply LinearMap.ext
    intro v
    simp only [Rmul, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.mulRight_apply]
    rw [hX, mul_smul_comm, smul_mul_assoc]
  have last :
      Ring.inverse beta • LinearMap.comp (Rmul eZe) (Rmul y) =
        LinearMap.comp (Rmul X) (Rmul y) := by
    apply LinearMap.ext
    intro v
    simp only [Rmul, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.mulRight_apply]
    rw [hX, mul_smul_comm]
  refine ⟨first, ?_, last⟩
  calc
    _ = LinearMap.comp (Rmul y) (Rmul X) := first.symm
    _ = LinearMap.comp (Rmul X) (Rmul y) := by
      apply LinearMap.ext
      intro v
      simp only [Rmul, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc, hXY]
    _ = _ := last.symm)

#print axioms EvaluatedStackedMapCommutation
