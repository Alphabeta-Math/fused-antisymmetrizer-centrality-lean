# Independent manuscript review

**Decision: ACCEPT the mathematical theorem and its complete algebraic proof.**
No mathematical repair is required in the centrality argument. Two small presentation clarifications below would make the diagrammatic provenance maximally precise; neither affects an inference in the proof.

Reviewed file:
`/home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean/english/fused-antisymmetrizer-centrality.tex`

SHA-256 at review: `9cad2e54701866b5a03956ccf5d995796a6ed6612b6e1e6858ef726e260f46d2`.

The entire TeX source was read. Exact comparison sources were arXiv:2001.11372v1 §3.1, Remark 3.3 and §9 (39)-(40), Conjecture 9.3 and proof of Proposition 9.5(1); arXiv:2602.20861v1 §6.3, (49), (51)-(52), Definition 6.8, Remark 6.12, Proposition 6.13 and Remark 6.14; and the owner's source/mackey-bimodules.tex passages described below. No Lean certification was performed or inferred.

## Scope, assumptions and normalization

1. With `r=N+1`, the statement is centrality in the corner for exactly r blocks. The manuscript correctly does not claim centrality after embedding in larger fused algebras. The positivity requirement is retained, and dropping the original §9 decreasing-order convention is justified because the proof never uses it.
2. The element `a=Σ(-q^-1)^ell(w) T_w` and `Γ=T_gamma` in the draft agree exactly with the source (39)-(40) and its algebraic interpretation. Gamma is the increasing first-point selection shuffle with the stated multiplication convention. The final source sandwich uses the algebra inverse, and the draft preserves that distinction until it proves the necessary equality.
3. In the 2026 paper, equation (51) is exactly `C^dagger_{w_r}=q^{r(r-1)/2}a`; its Definition 6.8 therefore differs by precisely that unit. The draft's weaker wording 'a nonzero power of q times the normalization' is correct. It could state the exponent for added precision.
4. The original parameter range includes q²=1 and excludes nontrivial roots of unity. All these parameters satisfy the manuscript's stronger general theorem. Over an arbitrary commutative ring, invertibility of Q_P implies invertibility of every `[j]_{q²}` appearing as a factor, and thus beta and, whenever a collision is possible, q+q^-1. There is no division by an ambient factorial, antisymmetrizer normalization or semisimplicity assumption. The all-k_i=1 case is handled correctly without requiring [2] to be a unit.

## Proof checks

### Relative norm

For each adjacent transposition, the claimed dichotomy is exhaustive: two adjacent values either lie in distinct shuffle parts (a two-element orbit of minimal representatives), or in one part and hence in consecutive positions there (the fixed-coset case `sd=dt`). In the latter case both products have increased length. The pairing formula `Y+T_sYT_s` and the displayed quadratic cancellation are exact over any commutative coefficient ring. The fixed term commutes because c is central in H_J. Thus the norm lemma proves ambient centrality directly and does not assume its intended conclusion.

### Additive double-coset decomposition

For arbitrary w, right sorting its values on the first r positions and their complement gives `w=d_A j` with additive lengths. The inversions removed are exactly the within-part inversions. Write alpha_i=|A∩B_i|. The blockwise shuffle p mapping the first alpha_i letters of B_i increasingly to A∩B_i gives `d_A=p d_alpha`. Its inversions count exactly the within-block selected/complement inversions. What remains is the cross-block count, equal to ell(d_alpha). Hence all three lengths add. The chosen p is indeed minimal modulo the displayed intersection subgroup K_alpha. This proves the minimum-length statement needed later; it is not merely a double-coset classification without length information.

### Collision cancellation

If alpha_i>=2, initially selected letters include two consecutive actual block positions, whose preimages are consecutive in {1,...,r}. Thus the equality of simple-generator products is length-additive on both sides. The q versus -q^-1 calculation is valid, and its scalar is a unit under the precise case in which it is used. The extension to every permutation of the double coset uses additive lengths and the already established centrality of a in H_J. The anti-automorphism gives exactly the reverse-sided assertion required later.

For clarity only, the sentence 'As a commutes with the second factor' could instead read 'As a is central in H_J'. Centrality in the first factor was already proved explicitly, so this is not a gap.

### Inverse replacement

The expansion of the inverse of a reduced positive lift has leading term T_{gamma^-1}, and every other word has strictly fewer factors. Standard multiplication cannot produce a basis term of length greater than the number of factors. The unique collision-free count vector is (1,...,1); every element of its double coset has length at least ell(gamma). All lower-length terms are therefore killed by the collision lemma after applying the anti-automorphism. The proof establishes the stronger equality `a Γ^-1 e=a T_{gamma^-1}e` and consequently the precise sandwich identity needed for compression. No generic specialization or 2026 conjecture is used.

### Compression scalar and final step

The sole surviving intersection is the product of the stabilizers of one first point in each block. The minimal P/K representatives have one-line block forms `[h,1,...,h-1,h+1,...,k_i]` and lengths h-1. The two e-actions contribute q^{2ell(u)}, producing exactly beta=prod_i[k_i]_{q²}, without an additional factorial or power of q. Compression of an ambient central element is central in the corner; division by beta is permitted. This closes the claimed endpoint.

## Diagrammatic provenance clarifications

These are precision recommendations, not mathematical repairs to the algebraic proof.

1. The source's group-algebra curl and double-coset machinery are accurately cited: §1.2 (source lines 330-453), §3.1 (whole-algebra centralizing curl, lines 837-850), §7.2 (double cosets from tableaux, lines 2870-2915), and §7.4 (finite-parabolic Mackey theorem beginning at 3041). The present matrix has shape 2×r, whereas Xiao's convention for P\W/J has P-blocks as rows and J-blocks as columns, giving r×2. Add the phrase 'the transpose of Xiao’s block-count matrix' after the display, or transpose the display. The selected counts, intersections and all following formulas are correct as written.
2. The q≠1 pictures are explicitly assigned the norm formula and the algebraic proof never invokes a graphical Hecke slide. Their interpretation as *actual adjunction curls* additionally refers to the usual Hecke Frobenius dual-basis construction. The draft does not prove that construction. Its operator/coupon interpretation is already enough for every proof step. To avoid suggesting that Xiao's group-algebra calculus itself supplies that deformation, the minimal clarification is: 'For general q, the following pictures abbreviate the explicit Hecke operator formulas; their equalities will be established algebraically.' If the author wants the literal adjunction-curl assertion rather than this abbreviation, add the standard conditional-expectation/dual-basis lemma for H_J⊂H_m. This is independent of centrality and does not require changing any argument below.

## Literature finding and certification limits

The draft's source wording correction is confirmed: CP proof of Proposition 9.5(1) calls an arbitrary nonzero generator of a one-dimensional ideal an idempotent. At q=1, N=1, k=(1,1), `1-s` is a generator but squares to `2(1-s)`. The correction to 'nonzero scalar multiple of a minimal central idempotent' is exact; the original centrality conclusion remains valid.

I independently established the same quantum norm/compression proof before reviewing this manuscript. This review checked every displayed algebraic inference against its own hypotheses. It is not a Lean proof or a claim that the computational receipts elsewhere in the project were inspected. The manuscript correctly separates English proof from subsequent Lean certification. No repository edits were made.
