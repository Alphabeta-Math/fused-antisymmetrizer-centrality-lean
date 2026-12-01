# Independent review of the combined manuscript

**Decision: ACCEPT. No mathematical gap requiring repair was found.**

Reviewed the complete TeX manuscript
`/home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean/english/fused-antisymmetrizer-kernel-and-centrality.tex`,
SHA256 `8c1b6ace521271daaee995b7075e1b80154568ab0fff752b47b17f8ddde14ed1`.

This is a mathematical review of the combined English proof, particularly
its new Section 7. The acceptance is based on the reasoning checked below,
not on the earlier finite computations. No additional tests were needed
or run for this manuscript review. No main-project files were edited.

## 1. Exact theorem and parameter scopes

The kernel theorem states the original characteristic-zero, split semisimple
setting: C(q), or C with q nonzero and q² not a nontrivial root of unity,
including q=±1. The final source explicitly retains N≥2 (CP §5 assumes N>1),
while the separate centrality theorem still allows r≥2. Its tower sequence
is positive and decreasing. These are
precisely the hypotheses needed in the all-n propagation proof, and the
manuscript does not import the wider arbitrary-ring claim into kernel
generation. The base-level kernel proof correctly allows unordered positive
block sizes.

The centrality theorem's wider ring statement remains valid: the assumed
unit block Poincare denominator makes beta a unit, and in every collision
case makes q+q^-1 a unit. The all-singleton case does not require that latter
unit. This argument does not cancel torsion or a zero divisor.

The source element is the original unnormalized antisymmetrizer, with the
original Gamma from CP (40). X uses the algebra inverse Gamma^-1. The norm
uses the positive reversed PBW lifts T_(d^-1). The manuscript preserves this
distinction and proves the sandwich replacement before using compression.
There is no unnoticed change of generator or normalization in passing from
centrality to kernel generation.

## 2. Trace duality and matrix-unit norm calculation

The self-adjoint ascent/descent matrix argument for the symmetric bilinear
form on the PBW basis is correct. It yields the involution-adjoint identity
and hence tau(T_v T_(w^-1))=delta_(v,w), symmetry of tau, and nondegeneracy.
This uses no positivity or conjugation. In particular it remains valid at
complex parameters and at q=±1. The product-parabolic trace is the tensor
product of the two canonical traces.

The matrix-unit lemma is correct: for trace Tr/s, the dual of E_ij is
s E_ji, so the Casimir insertion evaluates to s Tr(b) Id. Basis independence
is exactly the inverse tensor of the nondegenerate pairing.

The right-coset orientation in the relative-norm lemma is consistent:
w=du is length-additive, T_w=T_d T_u, and its dual is
T_(w^-1)=T_(u^-1) T_(d^-1). Therefore
C_H(b)=Norm_B^H(C_B(b)). Using a primitive MATRIX idempotent f_mu=E_11
rather than the central block identity is especially clean:

* C_B(f_mu)=s^B_mu z_mu;
* Tr_(V_lambda)(f_mu) equals the restriction multiplicity m_(lambda,mu);
* therefore Norm(z_mu)|V_lambda=(s_lambda/s^B_mu)m_(lambda,mu) Id.

There is no missing factor dim(U_mu), no assumption that B is commutative,
and no use of an algebra-inverse basis where the trace-dual basis is
required. The argument supplies a genuine general proof, not a
specialization heuristic.

## 3. Antisymmetrizer and Schur cancellation

The two generator eigenrelations show that a_r is supported only on the
one-dimensional sign block of H_r. Its sign eigenvalue is
p_r=sum_w q^(-2ell(w)). Because tau(a_r)=1, the Schur expansion gives
p_r=s_epsilon. Under the product trace the B Schur elements are
s_alpha s_nu. Thus the sign Schur element cancels exactly, leaving

    Z|V_lambda=s_lambda sum_nu m_(lambda;(epsilon,nu))/s_nu Id.

The cancellation is correct for the original unnormalized a_r. There is
no missing factorial or q-power. The nonzero Schur elements follow from
nondegeneracy on each simple matrix block over the specified field, so the
proof does not rely on an unproved hook formula or a generic-to-specialized
nonvanishing inference.

## 4. First-column restriction and the row bound

The first-column lemma is a complete direct seminormal calculation.
Fixing all later-label positions really partitions the standard-tableau
basis into H_r-stable summands V_alpha. Only prefix shape (1^r) contributes
sign. If lambda has exactly r rows, these prefix boxes are the entire first
column; deleting it and shifting remaining labels gives a bijection to
standard tableaux of the ordinary partition lambda-(1^r). Every spectator
generator swaps only later labels, and translating all remaining cells left
by one preserves their axial content differences and standardness. This
identifies the COMPLETE sign-isotypic B-module with
V_epsilon tensor V_(lambda-(1^r)), once, rather than merely proving that
this constituent occurs.

I checked the source formulas used here against CP (15)–(16) and (31)–(32)
in the original HTML. Formula (16) explicitly supplies q²=1
specializations. At q=-1 the balanced generators carry the corresponding
minus sign; the partition-labelled sign/trivial modules and the axial-
difference argument remain consistent. The H_0 empty-partition case is
explicitly and correctly included.

The row bound follows directly from dominance at prefix r: a partition
of total m dominating a positive r-part composition has its first r rows
already of size at least m, hence no later rows. Thus the only corner
kernel blocks at the base level have exactly r=N+1 rows. Their X scalar
s_lambda/(beta s_(lambda-(1^r))) is nonzero, and it is zero on every other
corner block. The semisimple block-identity argument therefore establishes
the whole base kernel ideal, not just centrality or existence of one
nonzero kernel action.

## 5. Independent verification of the full greedy-prefix propagation

I checked every case and prefix inequality of Lemma
`sorted-predecessor` directly; this is not acceptance by citation to CP
Theorem 8.3(3).

Let c=k_n and i be the last row with lambda_i≥c. Then
lambda_i≥c>lambda_(i+1). The displayed greedy formula gives
lambda_a≥mu_a≥lambda_(a+1) for all a, removes exactly c boxes, and
therefore yields a partition with a horizontal-strip difference.
Its two prefix formulas are correct. For a≥i, a≤n−1,

    L_(a+1)−c−K_a = Delta_(a+1)+k_(a+1)−c ≥ 0.

For a<i its slack is Delta_a≥0. Later prefixes have the total size;
dominance of lambda through n implies lambda has no rows after n, so
there is no unaccounted tail. Thus the initial mu is visible.

A horizontal strip can remove at most one entire row, proving the easy
length(lambda)>r case. In the remaining length-r to length-(r−1) case,
the last-zero choice gives Delta_(j−1)=0 and Delta_j>0, hence
lambda_j>k_j≥c. The whole plateau ending at j' has this same row length.
In particular j'≤i. If j'=r, then lambda_r>c and the greedy last row is
lambda_r−c>0, a contradiction. Thus j'<r.

The stated donor bound is valid in both possible cases:

* If j'<i, mu_(j')=lambda_(j')>lambda_(j'+1).
* If j'=i, mu_(j')=lambda_(j')−c+lambda_(j'+1), with
  lambda_(j')−c≥1.

Consequently decreasing donor row j' by one preserves its lower
interlacing bound and the partition inequality with the next row.
The new final row of length one is at most lambda_r. Even in the edge
case j'=r−1, the donor bound gives its old length at least lambda_r+1≥2,
so moving the box does not create a zero row above the new last row.
All upper interlacing bounds also remain valid.

Exactly prefixes j'≤a<r decrease by one. For a<i their old slack is
Delta_a>0. For a≥i their old slack is
Delta_(a+1)+k_(a+1)−c>0. Here a+1≤r and a≥j'≥j, so the required
strict Delta inequalities apply; decreasing k gives the other term
nonnegative. These are integer slacks at least one. Every modified prefix
still dominates (k_1,...,k_(n−1)); all other prefixes are unchanged.
This proves the required forbidden predecessor, with no missing row or
index case.

## 6. Support propagation and conclusion at all n

The fused branching edges used are the actual horizontal-strip edges.
Iterating the preceding lemma takes every later visible forbidden shape
back to a forbidden level-r shape. Descendants of a level-r shape cannot
lose rows because diagram inclusion holds at each edge. Hence the reached
vertices are exactly the Schur–Weyl kernel vertices.

Restriction to the split semisimple base algebra decomposes as a direct
sum. The included X acts by its nonzero base scalars on supported
constituents and by zero on the others, so it acts nontrivially exactly on
those higher blocks meeting the support. There is no cancellation across
direct summands. Every nonzero matrix generates a full matrix block as a
two-sided ideal; thus the support argument proves equality with the entire
kernel at every n>N. It does not require X to remain central after tower
inclusion. The first-isomorphism-theorem quotient assertion follows.

The unordered-tower warning is valid: the stated visible (3,2,1) example
at weight (1,1,1,3) has two added boxes in column 2 relative to (1,1,1),
so its skew shape is not a horizontal strip. The manuscript retains the
ordering hypothesis rather than silently broadening Conjecture 9.2.

## 7. Computational and certification claims; review limits

The computation claims agree with the exact scripts/results I previously
produced, including all 35 Laurent-polynomial centrality checks for (3,3,2)
and the rational seminormal tests at q=1,2,-1 with a two-dimensional
spectator block. The manuscript correctly treats them as diagnostics.

The existing 33-endpoint Lean library is explicitly attributed only to the
centrality/compression development. The text does not assert that this
English proof, those computations, or that existing library certify the new
kernel theorem. My ACCEPT decision is an English mathematical review,
not Lean certification, permission for a PR, or a publication action.

I reviewed the complete algebraic argument and the displayed diagram maps'
explicit algebraic typing. I did not independently reread the entire external
Xiao diagram source or inspect the newly built PDF rendering in this review.
Those reading limits do not supply a mathematical gap in the self-contained
algebraic argument. No repository edits, external messages, PRs, or extra
agents were used.

Final-source recheck: the change adding N≥2 to the kernel setup was read and
accepted; the final digest above binds that corrected source. The existing
English review supplies no additional Lean axioms or library-trust exception.
Any new Lean certificate must separately use the owner-authorized established
suppliers and pass its compiler/axiom evidence checks.
