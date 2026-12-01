import MackeyDiagrams.Dot

#check MackeyDiagrams.Dot
#check MackeyDiagrams.Dot.evalUp_apply
#check MackeyDiagrams.Dot.evalUp_intertwines_right
#check MackeyDiagrams.Dot.evalUp_then
#print axioms MackeyDiagrams.Dot.evalUp_intertwines_right
#print axioms MackeyDiagrams.Dot.evalUp_then

example {U : Type*} [Group U] {K G : Subgroup U} {a b : MackeyDiagrams.ConjEmbedding K G}
    (R : Type*) [CommRing R] (d : MackeyDiagrams.Dot a b) :
    MackeyDiagrams.Dot.evalUp R d =
      LinearMap.mulRight R (MonoidAlgebra.of R G (MackeyDiagrams.Dot.element d)) := by
  apply LinearMap.ext
  intro x
  exact MackeyDiagrams.Dot.evalUp_apply R d x
