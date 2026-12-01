# A concrete route for the missing horizontal-strip bridge

This is mathematical proof-route preparation for native Step4, not a registered Lean result or a replacement for any review/compiler gate. It retains the actual seminormal representations and original parameter scope. No new prerequisite IDs are mandated by this note.

## Exact coefficient convention

Read source: TauCeti91605393c18907b1fc127e1cd437538ba3767ebd, Algebra/TypeAHeckeAlgebra/Seminormal.lean, definitions around lines100–115 and seminormalRep_T_apply around line604. Put Q=q², [d]=additiveContent Q d, a(d)=Q^d/[d], and b(d)=seminormalOffDiag Q d. On tableau functions, g_i=qT_i acts at U as

    (g_i ψ)(U) = a(d) ψ(U) + b(d) ψ(U.swap i),

when the swap is legal; d is the content of the cell of i+1 minus the content of the cell of i. At d=1 this is Qψ(U), and at d=−1 it is −ψ(U). This is the function-coordinate convention; the coefficient on a basis vector uses the opposite axial distance.

For D>1, under nonzero quantum integers through the ambient shape size,

    b(−D)=1,
    b(D)=Q [D−1][D+1]/[D]²,
    (Q−a(−D))/b(−D)=[D+1]/[D],
    (Q−a(D))/b(D)=[D]/[D+1].

The factorization is the public theorem add_seminormalDiag_mul_seminormalDiag_neg. The ratio identities follow by [D+1]=1+Q[D] and [D]=[D−1]+Q^(D−1). They work at Q=1 as well. The private nonzero-exchange lemma in Seminormal/Irreducible.lean:80 is a useful proof-body lead, not an importable public supplier. Its public ingredients suffice for a local bridge.

## Fixed prefix and a skew tail

Fix a Young subdiagram μ⊆λ, a standard prefix on μ, and tail labels from |μ| through |λ|−1. The slice of ordinary standard λ-tableaux with that fixed prefix is the standard skew-tableau space for S=λ\μ. Internal tail generators preserve the slice. Their coordinate formulas are exactly those above, with contents in the ambient grid.

A precise formal implementation can use this slice of existing ordinary tableaux rather than introducing a new skew-representation interface. Cutting and rejoining prefix and tail gives the actual basis decomposition. Prefix generators act only on the ordinary μ-tableau coordinate. Tail generators act only on the skew coordinate. This is also useful for FirstColumnSignRestriction; do not assume it as an unproved datum.

## An explicit nonzero q-trivial vector for a horizontal strip

If S is horizontal, every upper-row cell x lies strictly to the right of every lower-row cell y in S. Indeed, the interlacing inequality λ_(i+1)≤μ_i bounds all lower-row cells to the left of the new cells in row i. Thus cells in different rows are incomparable in the product order, while each row is a chain. For each ordered cross-row pair (x,y) with x above y put

    D_xy = content(x)−content(y)>1,
    A_xy = [D_xy+1]/[D_xy].

For a standard tail tableau U define

    Ψ(U) = product over cross-row pairs (x,y) of
             A_xy if U(y)<U(x), and 1 otherwise.

The row-reading tail tableau U₀ has Ψ(U₀)=1. Every factor is nonzero: the content-difference bound for cells in λ gives D_xy<|λ|, hence D_xy+1≤|λ|. The public YoungDiagram.abs_cellContent_sub_lt_card supplies this bound; see also StandardTableau/Content.lean:86–97.

Swapping adjacent tail labels changes the relative order of precisely their pair. If the smaller label is in the upper cell, d=−D and Ψ(U.swap)/Ψ(U)=A_xy. If it is in the lower cell, d=D and the ratio is A_xy⁻¹. The displayed coefficient identities therefore give g_i Ψ=QΨ, hence T_i Ψ=qΨ. Same-row adjacent labels have d=1 and already satisfy this equation. There is no same-column pair in a horizontal strip. Empty tails use the unique empty tableau and the empty product1.

This provides existence without a generic-specialization inference, positivity argument or assumed q-Pieri theorem.

## Uniqueness and vanishing outside horizontal strips

The legal adjacent-swap graph of tail tableaux with fixed prefix is connected. Adapt the already compiled ordinary-tableau proof in Combinatorics/Young/StandardTableau/Swap.lean, reflTransGen_swap_rowSuperstandard: restrict the reading permutation and reading-sum argument to the tail. An inverted adjacent pair in the tail is in different rows and columns, so its swap is legal and preserves the prefix. The finite increasing-reading-sum induction ends at the row-reading tail. The ordinary public theorem itself does not state the fixed-prefix/skew version; that adaptation remains a local formal obligation. Do not import the unmerged external skew-connectivity PR as an established supplier.

All legal-swap off-diagonal coefficients are nonzero under the same regularity hypotheses. Thus a q-trivial eigenfunction whose coefficient at one tableau is zero vanishes on the whole slice. For a horizontal strip, subtracting ψ(U₀)Ψ proves the invariant space is exactly the one-dimensional span of Ψ.

If S has two cells in one column, choose adjacent vertical cells x<y. They form a cover in the product-order poset of S. There is a standard tail tableau assigning consecutive labels to this pair: the set L={z:z<y and z≠x} is an order ideal, contains every strict predecessor of x, and can be followed by x,y, then the remaining cells in linear-extension order. Downward closure of L follows from the cover property. This constructs one suitable tableau; it does not assert that arbitrary adjacent vertical cells have consecutive labels in every tableau (the source error recorded for CP Lemma6.1).

At that tableau the generator has d=−1, so a q-trivial eigenfunction satisfies (Q+1)ψ(U)=0. Here Q+1=[2]≠0. Connectivity and nonzero exchanges force ψ=0 on the entire slice. This proves the horizontal-strip criterion and multiplicity one for the actual tail q-symmetrizer image.

## Actual branching and dominance, without assuming a q-Young rule

The prefix/tail basis decomposition, followed by the actual normalized tail symmetrizer, gives one copy of V_μ exactly for horizontal λ/μ, and zero otherwise. Applying the preceding block symmetrizers gives the fused-corner branching rule: the surviving predecessor modules are the nonzero earlier corners with horizontal-strip tails. Every intertwiner and corner action must be instantiated on the actual algebras.

Dominance can then be connected to visibility using paths of horizontal strips. Along any path from the empty shape, the shape at level a has at most a rows, has size k₁+⋯+k_a, and is contained in the final λ. Its size is therefore at most the sum of the first a row lengths of λ. This proves the needed dominance necessity for a visible λ.

Conversely, for decreasing positive k, the ordinary greedy predecessor construction in the proof of SortedHorizontalStripPredecessor yields a horizontal-strip predecessor dominating the shorter weight, even before its extra forbidden-row repair. Induct down to the one-block case, where dominance forces a single row. The resulting path and the established branching rule prove visibility. Reuse the generic greedy helper from that endpoint if the proof author exposes it; otherwise make the required shared bridge explicit through the native coordinator. No unproved Kostka/Young-rule input is needed.

The accepted forbidden-predecessor endpoint then supplies a bad path back to level N+1. Combined with the already proved minimal kernel generator and actual corner inclusions, the final two-sided matrix-block argument completes propagation. These are genuine remaining Lean obligations, not hypotheses to add to FullKernelGeneration.

## The support statements suffice for the final ideal argument

The full theorem needs the support of branching and visibility, rather than a
separately packaged multiplicity-one classification. If constructing the whole
restriction isomorphism adds unnecessary Lean work, retain the same English
horizontal-strip method and prove the following local connections instead.
These remain real proof obligations, with no native proof credit from this note.

For each prefix shape μ inside λ, fixed-prefix tableaux give the actual tensor
coordinates Vμ ⊗ skew(λ/μ). Prefix generators act on Vμ and last-block generators
on the skew coordinate. It suffices to prove: (i) a horizontal strip supplies the
explicit nonzero common-q eigenvector Ψ described above, hence an injective
prefix-module intertwiner Vμ → Vλ with last-block q-invariant image; (ii) a
nonhorizontal skew shape has no common-q eigenvector, by the vertical-cover and
swap-connectivity argument above. Uniqueness of Ψ is available from connectivity,
but its full representation-theoretic packaging is not required for ideal support.

A nonzero vector fixed by all block q-symmetrizers can be split by the actual
prefix central matrix idempotents. A nonzero component remains fixed by earlier
block generators and is a common-q vector for the last block. Statement (ii)
forces a horizontal-strip predecessor; repeat to the empty prefix. A horizontal
strip increases the number of rows by at most one. The shape at level a therefore
has at most a rows and size k₁+⋯+kₐ, and its containment in λ proves the required
prefix dominance. Conversely, SortedStrip.greedy builds a horizontal-strip path
for each dominating λ; statement (i) builds nonzero block-invariant vectors
along it. This proves actual visibility in both directions.

For a visible forbidden λ, use the corrected forbidden predecessor repeatedly.
Statement (i), restricted to the earlier block-invariant space, carries a vector
on which the included X acts nontrivially into the next block-invariant space.
The new symmetrizer fixes its image, so the actual tower element X ⊗ e_new acts
nontrivially there. Repeat along the path. Matrix-block simplicity then gives
the full ideal. The normalized block-symmetrizer range/common-q-eigenspace
identification and the generator/intertwining comparisons must be proved for
the concrete operators; they cannot be left as assumptions. These are the same
essential reductions as the manuscript, with only the necessary support exposed.

## Further reduction using the now-compiled word-module row bound

There is a route that does not need the nonhorizontal vanishing direction or
skew swap connectivity at all. The existing MinimalSpectrum.corner_height
provides the additional ingredient. This is an optional implementation of the
same support-and-predecessor argument, not another target or Lean proof credit.

For visibility implies dominance, fix a block prefix of a blocks and p strands.
A nonzero vector fixed by all block symmetrizers is fixed by the prefix ones.
Decompose its actual H_p action using the compiled one-box branching coordinates,
or slice tableaux by their fixed tail. A nonzero component has prefix shape μ
of size p, with μ contained in λ, and is fixed by the first a block projectors.
The compiled word-module row bound gives height(μ)≤a. Consequently
p=|μ|≤λ₁+⋯+λₐ. This works for every prefix and proves dominance. It uses no
claim that a nonhorizontal tail has zero q-invariants. The normalization/range
comparison for the actual prefix symmetrizer and the actual prefix restriction
maps are still required; they cannot be assumed.

For dominance implies visibility, use SortedStrip.greedy and only the positive
horizontal-strip construction Ψ. For generation on bad visible λ, use the
forbidden predecessor and the same positive intertwiners. Thus no negative
branching theorem or multiplicity-one theorem is needed for these conclusions.

The positive intertwiner can be implemented directly on full tableau functions:
on the fibre whose first p labels have shape μ, multiply the function of the
restricted prefix tableau by Ψ of its tail; put zero off that fibre. Prefix
generators preserve Ψ and act on the prefix; tail generators preserve the prefix
and satisfy the checked adjacent-ratio equations. A row-reading extension of
any prefix tableau has Ψ=1, proving injectivity. This needs a prefix restriction
and row-reading extension, not connectivity of all skew tableaux.

Finally, vanishing of the included X on allowed λ also needs only prefix
restriction: every first-m_r prefix shape μ inside λ has height≤height(λ)≤N,
so the base spectrum kills it. Multiplication by the suffix symmetrizer cannot
change this zero operator. The compiled Jimbo height-cutoff theorem then gives
the actual tensor-action vanishing. Together with the positive bad-block support
and corner-ideal argument, this suffices for the original full endpoint. Record
this formal decomposition, if used, as a departure from packaging the entire
q-Pieri rule; it preserves the manuscript's essential reductions and scope.
