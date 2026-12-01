import MackeyDiagrams.LanguageChecks

open MackeyDiagrams
universe u v
variable {U : Type u} [Group U] {G : Subgroup U}
variable {R : Type v} [CommSemiring R]

namespace OwnerReuse

-- Exact local eligibility bridge for the manuscript's source-1 strand.
def regularSourceDot (a : ConjEmbedding (⊥ : Subgroup U) G) (g : G) : Dot a a where
  element := g
  intertwines := by
    intro h
    have hh : h = 1 := Subtype.ext h.property
    subst h
    simp

theorem owner_regular_dot_connection
    (a : ConjEmbedding (⊥ : Subgroup U) G) (g x : G) (c : R) :
    (DotLabel.upDrawing (Finsupp.single (regularSourceDot a g) c)).interpret.eval.toLinearMap
      (Finsupp.single x (1 : R)) = c • Finsupp.single (x * g) (1 : R) := by
  exact LanguageChecks.singleton_dot_basis (regularSourceDot a g) c x

end OwnerReuse

#print axioms OwnerReuse.owner_regular_dot_connection
