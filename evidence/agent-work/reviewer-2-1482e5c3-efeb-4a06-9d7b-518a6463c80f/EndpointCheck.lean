import Mathlib.Algebra.Module.LinearMap.Defs
import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

open scoped BigOperators

noncomputable def reviewedEndpoint : Prop :=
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

section CouponEvaluation
variable {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ)
local notation "H" => TauCeti.TypeAHeckeAlgebra R q m

example (x y h : H) (s : R) :
    (s • LinearMap.comp (LinearMap.mulRight H y) (LinearMap.mulRight H x)) h =
      s • ((h * x) * y) := rfl
end CouponEvaluation
