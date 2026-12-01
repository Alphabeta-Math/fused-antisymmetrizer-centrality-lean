import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.TensorProduct.Maps
import FusedCentrality.HeckeStandardBasisMultiplication

noncomputable def relativeNormInclusion {K : Type} [Field K] (q : Units K) (r s : Nat) :
    TensorProduct K (TauCeti.TypeAHeckeAlgebra K q r) (TauCeti.TypeAHeckeAlgebra K q s) →ₐ[K]
      TauCeti.TypeAHeckeAlgebra K q (r + s) :=
  Algebra.TensorProduct.lift
    (TauCeti.TypeAHeckeAlgebra.castAdd K q r s)
    (TauCeti.TypeAHeckeAlgebra.natAdd K q r s)
    (TauCeti.TypeAHeckeAlgebra.commute_castAdd_natAdd (R := K) (q := q))

noncomputable def relativeNormPositiveSum {K : Type} [Field K] (q : Units K) (r s : Nat)
    (c : Subalgebra.center K
      (TensorProduct K (TauCeti.TypeAHeckeAlgebra K q r) (TauCeti.TypeAHeckeAlgebra K q s))) :
    TauCeti.TypeAHeckeAlgebra K q (r + s) :=
  let cs := TauCeti.permCoxeterSystem (r + s)
  let J : Set (Fin (r + s - 1)) := {i |
    Fin.val (TauCeti.BraidGroup.strand i) < r ↔ Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
  let minimum := CoxeterSystem.IsMinimalCosetRep cs J
  letI : DecidablePred minimum := Classical.decPred minimum
  let D := Finset.filter minimum (Finset.univ : Finset (Equiv.Perm (Fin (r + s))))
  let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
  Finset.sum D (fun d => Tw d * relativeNormInclusion q r s c.val * Tw (d⁻¹))
