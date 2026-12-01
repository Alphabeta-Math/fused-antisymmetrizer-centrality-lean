import HorizontalTailConnection
import FullKernelSupportAudit

namespace FullKernelProof

open TauCeti TauCeti.TypeAHeckeAlgebra MinimalSpectrum

open private horizontalStripIntertwinerTarget diagramAction normalizedBlocks
  propagate_nonzero_on_horizontal_edge from FullKernelSupportAudit

theorem checkedHorizontalStripIntertwiner : horizontalStripIntertwinerTarget := by
  intro K _ q reg a b μ lam ha hab h
  exact FixedTail.horizontalTailIntertwiner q reg a b μ lam ha hab h

/-- A horizontal last-block edge carries a nonzero prefix action through the
concrete normalized block projector. Includes the empty block list. -/
theorem checkedNonzeroOnHorizontalEdge {K : Type} [Field K] (q : Kˣ) (reg : Regular q)
    (a : ℕ) {c : ℕ} (k : Fin c → ℕ) (x : H q a)
    (μ lam : YoungDiagram) (ha : a = μ.card) (hab : a + (∑ i, k i) = lam.card)
    (h : ∀ i : ℕ, lam.rowLen (i + 1) ≤ μ.rowLen i ∧ μ.rowLen i ≤ lam.rowLen i)
    (hx : diagramAction q reg ha x ≠ 0) :
    diagramAction q reg hab (castAdd K q a (∑ i, k i) x *
      natAdd K q a (∑ i, k i) (normalizedBlocks q k)) ≠ 0 := by
  obtain ⟨L, hL, hprefix, htail⟩ := checkedHorizontalStripIntertwiner q reg
    a (∑ i, k i) μ lam ha hab h
  exact propagate_nonzero_on_horizontal_edge q reg a k x μ lam ha hab
    L hL hprefix htail hx

#print axioms checkedHorizontalStripIntertwiner
#print axioms checkedNonzeroOnHorizontalEdge

end FullKernelProof
