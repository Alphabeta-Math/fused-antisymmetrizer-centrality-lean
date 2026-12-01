import FusedCentrality.ParabolicAntisymmetrizer
import Supplementary.PermParabolic

noncomputable def signRelativeNormBaseline (K : Type) [Field K] (q : Units K)
    (r s : Nat) : TauCeti.TypeAHeckeAlgebra K q (r + s) :=
  let m := r + s
  let cs := TauCeti.permCoxeterSystem m
  let prefixIndices : Set (Fin (m - 1)) :=
    {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
  let a := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs prefixIndices
    (-((q⁻¹ : Units K) : K))
  let minimum := CoxeterSystem.IsMinimalCosetRep cs (TauCeti.blockParabolicSet r s)
  letI : DecidablePred minimum := Classical.decPred minimum
  let D := Finset.filter minimum (Finset.univ : Finset (Equiv.Perm (Fin m)))
  let Tw : Equiv.Perm (Fin m) → TauCeti.TypeAHeckeAlgebra K q m :=
    TauCeti.TypeAHeckeAlgebra.Tw q cs
  Finset.sum D (fun d => Tw d * a * Tw (d⁻¹))

#print axioms signRelativeNormBaseline
