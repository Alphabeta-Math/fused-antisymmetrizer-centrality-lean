import MackeyDiagrams.Balanced
import MackeyDiagrams.MackeySummand

namespace OwnerConnection

variable {G : Type} [Group G] {P J K W : Subgroup G}

example (a : MackeyDiagrams.ConjEmbedding K P) (b : MackeyDiagrams.ConjEmbedding K J)
    (x y : P × J) :
    (MackeyDiagrams.Biset.balance (MackeyDiagrams.Biset.induction a)
        (MackeyDiagrams.Biset.restriction b)).r x y ↔
      ∃ k : K, x.1 * a.toHom k⁻¹ = y.1 ∧ b.toHom k * x.2 = y.2 := by
  change (∃ k : K, (1 : P) * x.1 * (a.toHom k)⁻¹ = y.1 ∧
    b.toHom k * x.2 * (1 : J)⁻¹ = y.2) ↔ _
  simp

example (a : MackeyDiagrams.ConjEmbedding P W) (b : MackeyDiagrams.ConjEmbedding J W)
    (x y : W × W) :
    (MackeyDiagrams.Biset.balance (MackeyDiagrams.Biset.restriction a)
        (MackeyDiagrams.Biset.induction b)).r x y ↔
      ∃ w : W, x.1 * w⁻¹ = y.1 ∧ w * x.2 = y.2 := by
  change (∃ w : W, a.toHom 1 * x.1 * w⁻¹ = y.1 ∧
    w * x.2 * (b.toHom 1)⁻¹ = y.2) ↔ _
  simp

#print axioms MackeyDiagrams.Biset.liftBalanced_pairLinear
#print axioms MackeyDiagrams.Biset.liftBalanced_unique
#print axioms MackeyDiagrams.Generator.mixedEquiv
#print axioms MackeyDiagrams.Generator.injective_mixedMultiplicationBasis
#print axioms MackeyDiagrams.Generator.mixedRange_eq_doubleCoset

end OwnerConnection
