import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification
import FusedCentrality.CentralRelativeNorm
import FusedCentrality.ParabolicAntisymmetrizer
import FusedCentrality.ExactParabolicCompression
import FusedCentrality.BlockParameterUnits
import FusedCentrality.ParabolicSymmetrizer
import FusedCentrality.FusedAntisymmetrizerIdentification

set_option maxHeartbeats 2000000

theorem FullCentrality : (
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
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units H := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
      ∃ (he : IsIdempotentElem e) (x : IsIdempotentElem.Corner he),
        (Subtype.val x : H) = X ∧ x ∈ Set.center (IsIdempotentElem.Corner he)
) :=
(by
  classical
  intro R _ q N r hr k hk m qInteger QP hQP H W cs length Tw coordinates P e
    I a b word Gamma X
  let samePart := fun x y : Fin m => (x.val < r ↔ y.val < r)
  let J : Set (Fin (m - 1)) := {i |
    samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
  let HJ := TauCeti.TypeAHeckeAlgebra.parabolic q J
  let isRepresentative := CoxeterSystem.IsMinimalCosetRep cs J
  let DJ := @Finset.filter W isRepresentative (Classical.decPred isRepresentative) Finset.univ
  let Z : H := DJ.sum (fun d => Tw d * a * Tw d⁻¹)
  let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
  have he : IsIdempotentElem e := (ParabolicSymmetrizer R q N hr k hk hQP).2.2.choose
  -- Alphabeta Math, “Full quantum relative-norm proof,” Step 1 uses a
  -- central label in H_J.
  -- https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/0422f3ae0d0ad5a05c92007cda95fd936e387131/evidence/exploration/quantum-norm.md
  -- Supply membership and lift ambient commutation to the parabolic subtype
  -- for the registered right-coset norm.
  obtain ⟨_, ha, hac⟩ := ParabolicAntisymmetrizer R q N hr k hk hQP
  let c : HJ := ⟨a, ha⟩
  have hZ (h : H) : Commute Z h :=
    CentralRelativeNorm R q N hr k hk hQP c (fun v => Subtype.ext (hac v).eq) h
  -- Steps 2–4 and manuscript Proposition 5.1 are supplied by the registered
  -- compression. The word identification enters there, through
  -- FusedAntisymmetrizerIdentification, and the inverse replacement is made
  -- inside the sandwich. Here Gamma stays the unit specified by Eq. (5).
  have hCompression : e * Z * e = beta • X :=
    ExactParabolicCompression R q N hr k hk hQP
  have hBeta : IsUnit beta :=
    IsUnit.prod_univ_iff.mpr (BlockParameterUnits R q N hr k hk hQP).2.1
  -- The conclusion of Step 4 uses the actual inverse of the scalar beta in R.
  -- CP, arXiv:2001.11372v1, proof of Proposition 9.5(1), calls a nonzero
  -- generator of a one-dimensional semisimple ideal an idempotent.
  -- In C[S_2], 1 - s instead squares to 2(1 - s). The generator is a
  -- nonzero scalar multiple of an idempotent. This proof uses the proved
  -- idempotence of e and the unit beta, so this wording error has no role.
  obtain ⟨u, hu⟩ := hBeta
  have hX : X = (↑u⁻¹ : R) • (e * Z * e) := by
    rw [hCompression, ← hu, smul_smul]
    simp
  have hXMem : X ∈ Subsemigroup.corner e := by
    exact ⟨(↑Gamma : H) * a * (↑Gamma⁻¹ : H), by simp only [X, mul_assoc]⟩
  let x : IsIdempotentElem.Corner he := ⟨X, hXMem⟩
  refine ⟨he, x, rfl, Semigroup.mem_center_iff.mpr ?_⟩
  intro y
  let Y : H := Subtype.val y
  have hy : Y ∈ Subsemigroup.corner e := y.property
  obtain ⟨hey, hye⟩ := (Subsemigroup.mem_corner_iff he).mp hy
  -- The last calculation of Step 4 is carried out in H, then transported
  -- to the actual corner by subtype extensionality.
  have hCorner : (e * Z * e) * Y = Y * (e * Z * e) := calc
    (e * Z * e) * Y = e * (Z * Y) := by
      rw [mul_assoc (e * Z) e Y, hey, mul_assoc e Z Y]
    _ = Y * Z := by
      rw [(hZ Y).eq, ← mul_assoc e Y Z, hey]
    _ = Y * (e * Z * e) := by
      symm
      calc
        Y * (e * Z * e) = (Y * e) * Z * e := by simp only [mul_assoc]
        _ = Y * Z := by
          rw [hye, mul_assoc Y Z e, (hZ e).eq, ← mul_assoc Y e Z, hye]
  apply Subtype.ext
  change Y * X = X * Y
  calc
    Y * X = Y * ((↑u⁻¹ : R) • (e * Z * e)) := congrArg (Y * ·) hX
    _ = (↑u⁻¹ : R) • (Y * (e * Z * e)) := mul_smul_comm _ _ _
    _ = (↑u⁻¹ : R) • ((e * Z * e) * Y) := congrArg ((↑u⁻¹ : R) • ·) hCorner.symm
    _ = ((↑u⁻¹ : R) • (e * Z * e)) * Y := (smul_mul_assoc _ _ _).symm
    _ = X * Y := congrArg (· * Y) hX.symm)

#print axioms FullCentrality
