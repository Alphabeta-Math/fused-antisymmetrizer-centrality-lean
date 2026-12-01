# Independent review of combined kernel/centrality manuscript

Reviewed 2 December 2026. Source: `/home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean/english/fused-antisymmetrizer-kernel-and-centrality.tex`, SHA-256 `8c1b6ace521271daaee995b7075e1b80154568ab0fff752b47b17f8ddde14ed1`. The current PDF has 12 pages and SHA-256 `2b70c804ffda37eab21b6221b88b0179ee286ae272f999415d1f221e717a6cfb`. I read the complete source, the new Section 7 in detail, and the source passages cited below. No project edit was made.

## Verdict: ACCEPT

The complete English proof is correct in the original CP scope. I found no remaining gap in the trace/norm calculation, first-column multiplicity, kernel support, or the now self-contained greedy propagation argument.

The one source-range qualification raised during review has been repaired exactly: the kernel setup now explicitly assumes `N≥2`, citing CP §5, p. 22 (“Let also N>1”), while the separate centrality theorem retains `r≥2`. I checked the actual revised TeX and its rebuilt 12-page PDF; page 2 of the PDF contains the corrected scope. Thus no additional N=1 kernel assertion is left implicit, and the original conjecture is preserved in full.

## Checks of the new proof

### Theorem 1.2 and exact generator

The field scope C(q), or C with q≠0 and q² not a nontrivial root of unity, correctly includes q=±1. The decreasing-positive-block assumption is retained for propagation. The theorem uses exactly the chain inclusion `x↦x⊗e_{k_{s+1}}`, and the generator is the previously defined `e_r Γ a_r Γ⁻¹ e_r` with an **algebra** inverse. The ambient all-ring centrality theorem is not improperly used to assert all-ring kernel generation. The separate unordered-tower claim is explicitly disclaimed.

### Canonical trace and Schur weights

The bilinear-form proof of the dual-basis identity is sound. On each ascent/descent pair the left-generator matrix is symmetric; adjoints reverse a word, giving `τ(T_vT_{w⁻¹})=δ_{v,w}`. This proves both nondegeneracy and cyclicity without a positivity assertion. The trace restriction to the Young parabolic is exactly the product trace.

The matrix-block characterization of a trace shows that all Schur coefficients are nonzero. No hook formula or generic-specialization nonvanishing step is hidden here.

### Higman and relative norm

Lemma 7.1's matrix-unit computation is correct and basis independent. Lemma 7.2 correctly factors the full Higman sum by `w=du`, with length additivity and positive reversed lifts. Its use of a **primitive matrix idempotent E11**, rather than the central block identity, removes the dimension factor: on restriction its trace is the multiplicity. This proves exactly the displayed relative-norm scalar formula; no `dim U_μ` factor is missing.

The unnormalized antisymmetrizer acts by `p_r=Σq^{-2ℓ}` on the sign line. Its identity coefficient is 1, so `p_r=s_ε` for the canonical trace. The sign Schur factor therefore cancels exactly once in the norm-spectrum formula. This matches the already verified compression scalar β.

### First-column restriction

The proof gives an actual decomposition of the seminormal basis by the fixed positions of all later labels. Each prefix subspace is the irreducible V_α with exactly the same content matrices. Only the column prefix carries the sign character. For λ with exactly r rows, the column is fixed uniquely and removing it leaves the ordinary spectator partition λ−(1^r), translated uniformly by one column. Tail content differences are preserved, so the spectator is exactly one V_ν. The cases of fewer rows and empty spectator are correctly handled.

CP equations (15)–(16), together with the prefix/tail map in (31)–(32), are the right source anchors. At q=±1 formula (16) has nonzero axial-distance denominators; `[d]_1=d` and `[d]_{−1}=(-1)^{d−1}d` for d≠0. Thus the proof covers all stated parameters directly.

### Corner support and base kernel

Dominance through row r correctly forces every visible corner label to have at most r rows. The spectrum is zero below r rows and `s_λ/(β s_{λ−(1^r)})` on each r-row block. Both numerator/denominator Schur elements are nonzero and β is invertible at every allowed parameter. Compression retains that scalar on eV_λ. The full-matrix ideal argument then proves equality with the entire base kernel, rather than only membership or a dimension bound.

### Self-contained greedy propagation

The new proof no longer relies on the erroneous parts of CP Lemma 6.2/Theorem 8.3(3). Its greedy formula is explicit, interlaces λ, removes precisely c=k_n boxes, and has the stated prefix sums. Dominance of μ is proved directly for all relevant prefixes using `k_{a+1}≥c`; later prefixes have the fixed total size. Dominance of λ already ensures it has at most n rows, and the same total-size inequalities ensure μ has at most n−1 rows.

The difficult branch `ℓλ=r`, `ℓμ=r−1` is repaired correctly. The selected j′ satisfies j′≤i and j′<r. In both possibilities j′<i or j′=i, the inequality `μ_{j′}≥λ_{j′+1}+1` is valid. It preserves interlacing after the one-box move, including j′=r−1. The changed prefix range is exactly `j′≤a<r`; the two possible integer slacks are strictly positive there, so subtracting one preserves dominance. The new row of size 1 remains inside λ. Hence the result is a genuine visible horizontal-strip predecessor with r rows.

The final backward-path induction and the full-matrix support argument are correct. Centrality after inclusion into a higher fused algebra is unnecessary and is not asserted.

## Source/provenance and presentation checks

- The original centrality sections retain the already repaired typed curl, admissible regular-source-1 dots, matching Mackey boundaries and inverse conjugation label. The new trace coupons are defined and evaluated explicitly; they do not introduce an unproved diagram slide.
- The manuscript explicitly distinguishes the existing 33-endpoint centrality/compression certification from the new kernel-generation English proof. It does **not** claim that new native Lean certification of Conjecture 9.2 has already completed.
- The source's propagation proof errors are acknowledged rather than reproduced. The new proof establishes greedy dominance itself, so the audited defect in the source's ancillary proof does not leave a dependency gap here.
- The bibliography retains the required explicit link `https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean`.
- I verified the later source's Conjecture 6.11(a) is kernel generation by X, while (b) and (c) concern Y and equality of generators; Remark 6.12 repeats centrality. The combined manuscript's description is accurate and does not claim those distinct assertions.

No further repair is requested. This acceptance is bound to the current TeX and PDF hashes above. It concerns a complete English proof of the original Conjectures 9.2 and 9.3 in their stated scopes; it gives no PR authorization and asserts no new Lean proof credit.
