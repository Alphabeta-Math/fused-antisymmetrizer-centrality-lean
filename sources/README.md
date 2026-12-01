# Source provenance and exact problem scope

**Read [the current owner directions](../OWNER-DIRECTION.md) before Lean
planning or proof work.** Existing owner proofs have priority, and compiler
versions are acceptable when their exact compilation evidence is retained.
The supervisor checked the current source and `.olean` hashes against
successful receipts for six relevant owner declarations; see
[`provenance/owner-suppliers.json`](../provenance/owner-suppliers.json).
Applicability to the new endpoints remains a separate native connection check.

The current target is Crampé–Poulain d’Andecy **Conjecture 9.2**, kernel generation, in its original parameter and decreasing-positive-block range. The combined [English manuscript](../english/fused-antisymmetrizer-kernel-and-centrality.pdf) gives the full argument and has two accepted English reviews; its additional Lean verification remains pending. The [coverage update](../docs/kernel-generation/lean-coverage/VERIFIED-COVERAGE-UPDATE.md) distinguishes compiled suppliers from remaining proof obligations. The kernel source audit and corrections are recorded in [the literature-error report](../docs/kernel-generation/literature-errors.md).

The earlier 33-endpoint development resolves **Conjecture 9.3**, centrality of the fused antisymmetrizer at `r=N+1` blocks. Its normalization is the signed Hecke sum in §9, equations (39)–(40) and Proposition 9.4, using the algebra inverse of the positive braid lift. The conjecture occurs on PDF page 42 of [arXiv:2001.11372v1](https://arxiv.org/abs/2001.11372v1). The entire paper was downloaded; the initial centrality inspection concentrated on §3.1, Remark 3.3 and §9.

[Guilhot–Poulain d’Andecy, arXiv:2602.20861v1](https://arxiv.org/abs/2602.20861v1), Remark 6.12 (PDF page 34), still describes centrality as conjectural. Definition 6.8 and Proposition 6.13 were checked for exact lift conventions. Their antisymmetrizer normalization differs by `q^(r(r−1)/2)`, an invertible scalar.

Ian Xiao’s [string-diagram paper](https://getcurious.cc/downloads/mackey-bimodules.pdf) supplies the regular induction/restriction semantics, whole-centralizing-algebra curl formula, finite-parabolic double-coset matrices, block intersections and Mackey decomposition. The locally read TeX source is `/home/lazyinspirit/Projects/mackey-bimodule-diagrams-lean/source/mackey-bimodules.tex`; `DIAGRAMS.md` and the current project README were also read. Cached and currently published versions must not be assumed identical. Exact hashes are in `manifest.json`.

The Hecke relative norm, collision cancellation, inverse replacement and compression scalar are proved in the new manuscript. No q-deformed slide is claimed as a pre-existing theorem of Xiao’s group-algebra diagram calculus.

## Confirmed source wording correction

In arXiv:2001.11372v1, proof of Proposition 9.5(1), a generator of a one-dimensional semisimple ideal is called a minimal central idempotent. It is in general a **nonzero scalar multiple** of such an idempotent. For example, at `q=1`, `1−s ∈ ℂ[S₂]` generates a one-dimensional ideal and has square `2(1−s)`. The source’s centrality conclusion remains correct. This is a normalization wording correction, not a counterexample to Conjecture 9.3.

## Submission boundary

The Left to Solve entry `arxiv-2001.11372` summarizes kernel generation. The earlier centrality-only manuscript and its 33 Lean endpoints do not settle that question. The current combined manuscript addresses Conjecture 9.2, but the owner withholds every PR until the original target and its requested verification are complete. The old centrality-only submission preparation is retained as history and must not be submitted as a substitute. No site acceptance, credited solve or worldwide priority is asserted.

## Historical Lean coverage leads for native Step 2

The supervisor inspected Tau Ceti source at exact revision
`f6a70c1b68fb4b512b07b51ae3725c4785d8a768` (Apache-2.0). Its current
toolchain is Lean **4.37.0-rc1**, so it is a source-adaptation lead rather
than an automatically importable dependency. The native project subsequently moved to Lean 4.36 (see below).

- `TauCeti/GroupTheory/Coxeter/Hecke/Basic.lean`: the actual quotient
  presentation `CoxeterMatrix.HeckeAlgebra`, `Tw`, `Tw_mul_Tw`, standard
  generator multiplication and `span_range_Tw`.
- `TauCeti/GroupTheory/Coxeter/Hecke/Basis.lean`: `basisTw` and a faithful
  regular representation over every commutative semiring.
- `TauCeti/Algebra/TypeAHeckeAlgebra/Basis.lean`: actual
  `TauCeti.TypeAHeckeAlgebra.basisTw` on the quotient type-A algebra.
- `TauCeti/Algebra/TypeAHeckeAlgebra/Parabolic/Basic.lean`: parabolic
  subalgebras, coset bases, `parabolicCosetEquivRight` and its left analogue.
- `TauCeti/Algebra/TypeAHeckeAlgebra/Symmetrizer/Basic.lean`:
  `parabolicEigenSum`, its two-sided generator eigenrelations and
  quasi-idempotence, without a genericity assumption.
- `TauCeti/Algebra/TypeAHeckeAlgebra/Symmetrizer/Normalization.lean`,
  `TauCeti/GroupTheory/Perm/Coxeter.lean`, `Perm/Parabolic.lean`,
  `Perm/Poincare.lean`, and `Coxeter/Parabolic.lean` are promising
  further suppliers. These last files have not all been read in full.

Canonical source prefix:
`https://github.com/TauCetiProject/TauCeti/blob/f6a70c1b68fb4b512b07b51ae3725c4785d8a768/`.
The native investigator must check exact statements, dependencies and
backport compatibility before admitting uses to the ledger. At that initial investigation stage, no compilation or axiom audit of
these source leads had been performed. Current checked native suppliers
and their receipts are listed in [verification/FOUNDATIONS.md](../verification/FOUNDATIONS.md).

## Native supplier selection after Step 2

Before any translation or proof, the native package moved to Lean 4.36.0-rc2, mathlib `048fffa1dbcd080d3058fab41d8c188168595c22` and TauCeti `b2350004c40546f72a9ed4f47921b94b9517174e`, matching the owner’s existing Kronecker workspace. This is a different revision from the historical source investigation above. Exact endpoint applicability must be checked at the selected pins. Missing Hecke foundation modules are compiled in this project’s private cache, leaving owner library sources and artifacts unchanged.

The [saved site response](site-status-response.json) records the initial check, when the source entry was unformalized with no recorded solution. The [open-status dossier](open-status-check.md) records the 2026 source and search limits. These dated records are not a claim of an exhaustive worldwide status check.
