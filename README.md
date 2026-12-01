# Centrality of fused antisymmetrizers

English proof of Crampé–Poulain d’Andecy, [arXiv:2001.11372, Conjecture 9.3](https://arxiv.org/html/2001.11372#S9.SS1). By **Ian Xiao (Alphabeta-Math)**, with Codex and GPT-6.1 Sol proof assistants.

- **[English PDF](english/fused-antisymmetrizer-centrality.pdf)**
- [LaTeX source](english/fused-antisymmetrizer-centrality.tex)
- [Source provenance and scope](sources/README.md)
- [Exact computational checks and exploration](evidence/exploration)
- [Reproducible experiments](experiments)

For positive block sizes `k₁,…,kᵣ`, let `P` be the Young parabolic in `Sₘ`, `e` its normalized Hecke symmetrizer, and `aᵣ` the antisymmetrizer on the first `r` points. The proof establishes

\[
e\mathcal N_{S_r\times S_{m-r}}^{S_m}(a_r)e
=\left(\prod_i[k_i]_{q^2}\right)eT_\gamma a_r(T_\gamma)^{-1}e.
\]

The relative norm is central, and its scalar is invertible wherever the block symmetrizers exist. This proves centrality for every parameter in the original conjecture, with an extension to permitted nonsemisimple specializations. The English proof uses Ian Xiao’s bimodule string diagrams, finite parabolic Mackey decomposition and curl interpretation, and proves the required Hecke extensions explicitly.

This is **centrality at exactly `r=N+1` blocks**. It does not assert the different kernel-generation Conjecture 9.2 or solve the entire broader [Left to Solve catalogue entry](https://lefttosolve.com/p/arxiv-2001.11372).

## Lean verification

Native Lean workflow Steps 2–4 are being prepared. No Lean proof completion or site acceptance is currently asserted. The package targets **Lean 4.33.1** and mathlib **`0df444a360eaa60ab8c11dca51a86af692955474`**, matching the reference `wreath-mixed-hom-lean` repository and Left to Solve package.

The final repository will retain exact English–Lean statement reviews, compiler and axiom receipts, dependency provenance and reproducible build commands. Those records, rather than this preliminary README, determine formal completion.

## Submission

The `submission/` directory will contain a source-scoped proposed statement and its exact companion proof. This question is not yet stated in Lean on Left to Solve. Maintainers will need to distinguish Conjecture 9.3 from the catalogue’s kernel-generation description. No PR has been opened.

## Attribution and licence

The conjecture is due to Nicolas Crampé and Loïc Poulain d’Andecy. The string-diagram theory is Ian Xiao’s [Bimodule String Diagrams and the Generalized Mackey Decomposition](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).

Original project content is released under Apache-2.0; external sources retain their own licences. See [NOTICE](NOTICE). Codex assisted with proof exploration, exact computation, writing and formalization. English proof review is separate from Lean verification and from any assessment of worldwide priority.
