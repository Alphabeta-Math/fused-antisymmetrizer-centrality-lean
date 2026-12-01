---
title: Kernel generation in fused Hecke algebras
date: 2026-12-02
summary: A relative-norm compression, a nonzero Schur-ratio calculation, and horizontal-strip propagation prove the original fused-antisymmetrizer kernel conjecture.
status: ai-draft
problem: arxiv-2001.11372
submitted_by: Alphabeta-Math
author: AI draft prepared by Codex for Ian Xiao (Alphabeta-Math)
---

> Local submission draft. The full theorem has passed the Lean kernel and
> standard-axiom audit. Run-level dependency verification is complete; standalone
> replay and the closed-wrapper audits have passed. No LeftToSolve checker acceptance is claimed.

Ian Xiao's bimodule string diagrams and parabolic Mackey decomposition lead to
a proof of Crampé–Poulain d'Andecy's **Conjecture 9.2**, the kernel-generation
question associated with `arxiv-2001.11372`. The companion centrality statement,
Conjecture 9.3, is also proved. The full English proof is available as a
[twelve-page PDF](https://getcurious.cc/downloads/fused-antisymmetrizer-kernel-and-centrality.pdf),
with [LaTeX, Lean sources and compilation evidence](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean).

## The exact statement

Let \(N\ge2\), \(n>N\), and \(k_1\ge\cdots\ge k_n>0\). Work over

- \(K=\mathbb C(q)\), with \(q\) indeterminate; or
- \(K=\mathbb C\), with \(q\ne0\) and \(q^2\) not a nontrivial root of unity.

The specializations \(q=1\) and \(q=-1\) are included. Use the normalized
type-A Hecke relation \((T_i-q)(T_i+q^{-1})=0\). If \(e_n\) is the block
q-symmetrizer and \(m_n=\sum_{i=1}^n k_i\), put

\[
A_n=e_n H_{m_n}(K,q)e_n.
\]

Let \(r=N+1\). The proposed relation is the actual fused antisymmetrizer

\[
X=e_r\Gamma a_r\Gamma^{-1}e_r,
\]

where the unnormalized antisymmetrizer on the first \(r\) strands is

\[
a_r=\sum_{w\in S_r}(-q^{-1})^{\ell(w)}T_w,
\]

and the specified braid lift is

\[
\Gamma=\prod_{i=1}^r
  (T_{b_i}\cdots T_i),\qquad b_i=\sum_{j<i}k_j.
\]

An empty factor is the identity. The inverse is the **algebra inverse** of
the specified braid lift. The tower inclusion places this element on the first
\(r\) blocks and multiplies by the remaining block symmetrizer. For the fused
tensor action \(\rho_{N,n}\), the result is

\[
\ker\rho_{N,n}=\langle\iota_{r,n}(X)\rangle_{\mathrm{two\text{-}sided}},
\qquad
A_n/\langle\iota_{r,n}(X)\rangle\cong\operatorname{im}\rho_{N,n}.
\]

This is the full decreasing-positive-block conjecture. The first-failure-level
result \(n=r\) additionally permits unordered positive block sizes. The formal
declaration uses the concrete tensor/Jimbo action restricted to the image of
the block projector; it does not assume a kernel classification or q-Pieri
rule. The source identifies this image with its quantum-group centralizer in
Theorem 5.1. The kernel and quotient-to-image assertions are the ones proved here.
See [FullKernelGeneration](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/FusedCentrality/FullKernelGeneration.lean).

## The diagrammatic reduction

The relative norm of the prefix antisymmetrizer is a central element \(Z\).
In Xiao's [bimodule string-diagram language](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean),
it is an evaluated transfer curl. Resolving it by parabolic Mackey summands
separates collision components from the unique transversal component. The
collision components vanish by incompatible q-symmetric and q-antisymmetric
eigenrelations. The surviving component gives the exact identity

\[
e_rZe_r=\beta X,\qquad \beta=\prod_{i=1}^{r}[k_i]_{q^2}.
\]

Here \([j]_{q^2}=1+q^2+\cdots+q^{2(j-1)}\). The factor is a unit at every admitted parameter. These are identities of
actual evaluated bimodule maps and Hecke operators; no additional diagram
axioms are introduced. They give centrality of \(X\) in \(A_r\).
See [ExactParabolicCompression](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/FusedCentrality/ExactParabolicCompression.lean)
and [FullCentrality](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/FusedCentrality/FullCentrality.lean).

## Why the generator is nonzero on every required block

The canonical trace is normalized by \(\tau(T_w)=\delta_{w,1}\). Its Schur
elements are defined by \(\tau=\sum_\lambda s_\lambda^{-1}\operatorname{tr}_{V_\lambda}\).
It has dual PBW bases \(T_w,T_{w^{-1}}\). A matrix-unit
calculation evaluates its closed trace coupon on a simple block. For a relative
norm, test with a primitive rank-one idempotent in the parabolic algebra. Its
trace after inclusion is the restriction multiplicity. This yields the
relative-norm character formula without an extra spectator dimension.
The relevant checked declarations are
[HeckeCanonicalTraceDuality](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/FusedCentrality/HeckeCanonicalTraceDuality.lean),
[MatrixUnitHigmanTrace](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/FusedCentrality/MatrixUnitHigmanTrace.lean), and
[RelativeNormCharacterFormula](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/FusedCentrality/RelativeNormCharacterFormula.lean).

At \(r=N+1\) blocks, every visible shape has height at most \(r\). For a shape
of height \(r\), the prefix sign part is the tail module obtained by deleting
the whole first column. The sign Schur normalization cancels, and \(X\) acts
on the corresponding corner block by

\[
\frac{s_\lambda}{\beta\,s_{\lambda-(1^r)}}\ne0.
\]

The Schur elements are units because the concrete split algebra has a
nondegenerate symmetric trace. This proves nonvanishing at each admitted
parameter directly. The actual word representation supplies the kernel height
cutoff. Thus \(X\) generates the kernel at the first failure level.
See [FirstColumnSignRestriction](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/FusedCentrality/FirstColumnSignRestriction.lean),
[MinimalKernelSpectrum](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/FusedCentrality/MinimalKernelSpectrum.lean), and
[MinimalKernelGeneration](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/FusedCentrality/MinimalKernelGeneration.lean).

## Propagation to every higher level

The corrected sorted predecessor lemma gives every visible forbidden shape a
forbidden horizontal-strip predecessor. Positive horizontal-strip maps carry
the nonzero generator action along that path. The formal proof derives the
necessary dominance inequalities from ordinary prefix restriction and the
checked word-module row bound. It constructs the positive maps from explicit
seminormal quantum-integer weights. The included generator can be nonscalar
at higher levels; compressed matrix units prove the required two-sided ideal
membership from its nonzero block support.
See [SortedHorizontalStripPredecessor](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/FusedCentrality/SortedHorizontalStripPredecessor.lean)
and the full theorem linked above. The [English–Lean map](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/verification/ENGLISH_LEAN_MAP.md)
records formal adaptations and proof reuse.

## Sources, verification and credit

The original source is Crampé–Poulain d'Andecy,
[arXiv:2001.11372v1](https://arxiv.org/abs/2001.11372v1), §9, Conjectures 9.2
and 9.3. Guilhot–Poulain d'Andecy,
[arXiv:2602.20861v1](https://arxiv.org/abs/2602.20861v1), still lists the
corresponding generator question in Conjecture 6.11(a) and centrality in
Remark 6.12. The project's status checks and source corrections are retained
with their reading limits; no claim of exhaustive worldwide priority is made.

The formalization retains the existing 33 centrality/compression endpoints at
Lean 4.36.0-rc2 and adds ten kernel endpoints at Lean 4.37.0-rc1. The selected
mathlib and TauCeti revisions, actual compiler output, source/artifact hashes
and recursive axiom audits accompany the source. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted. The [final standalone replay](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/evidence/workspace-verification/receipt.json) and
[native proof graph](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/proof-graph.json) have passed. The normal write-up route still awaits the site’s own checker acceptance and confirmed statement review.

Ian Xiao (Alphabeta-Math) is the author and owner of the agent-assisted work.
Codex and three GPT-6.1 Sol/high assistants contributed proof exploration,
counterexample tests, English proof review and optional checked support; the native Lean workflow used
GPT-6.2 Sol/high proof authors, helpers and the continuing dependency
coordinator. Existing owner proofs and the checked matrix-unit helper proofs
were reused with attribution. The construction builds on the cited work of
Crampé, Guilhot, Poulain d'Andecy, the Lean/mathlib community and TauCeti.

This AI-draft write-up text is offered under CC BY-SA 4.0, as required by the
LeftToSolve write-up process. The linked Lean code and source repositories retain
their stated licenses.
