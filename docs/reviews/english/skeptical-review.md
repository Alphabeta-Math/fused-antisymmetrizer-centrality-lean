# Independent skeptic review

**Decision: accept. No mathematical repair is required.**

Reviewed the complete source:
`/home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean/english/fused-antisymmetrizer-centrality.tex`

SHA256: `70ca4793307b15478c96bdee8792a2eca470ed9f71c5fdfae6fcbf4774ae0ebb`.

This was an independent mathematical reading of the complete manuscript,
with special attention to arbitrary commutative coefficient rings, torsion,
allowed roots, normalization, coset orientation, the length-additive
representative paragraph, and the exact computation claims. No further tests
were run for this manuscript review; the earlier exact computations are
recorded in `counterexample-search-report.md`.

## Arbitrary rings and special parameters

The argument works over every commutative unital R under its stated unit
hypotheses. It does not cancel a possibly vanishing nonunit or appeal to
specialization from a characteristic-zero field. In particular:

* Since Q_P is a unit, every factor [j]_(q²) occurring in it is a unit.
  Thus beta=product_i[ki]_(q²) is a unit.
* A collision entails some ki≥2, so [2]_(q²)=1+q² occurs in Q_P.
  Therefore q+q^-1=q^-1[2]_(q²) is a unit even in a ring with torsion or
  zero divisors. The collision cancellation is valid there.
* If every ki=1, no collision is possible, Gamma=e=1, and the ordinary
  antisymmetrizer is central by its explicit generator eigenrelations.
  The proof never needs q+q^-1 to be invertible in this exceptional case.
* The original complex parameter range makes Q_P nonzero. Other roots
  are correctly permitted exactly when the displayed Q_P is invertible.
  The manuscript does not impose the misleading condition q^(2j)≠1 at
  q²=1; its actual polynomial-unit formulation handles q²=1 correctly.

The standard PBW basis and multiplication rule for the type-A Hecke algebra
are valid over the specified arbitrary ring (by the standard integral Hecke
algebra and base change). No semisimplicity is used by any subsequent step.

## Coset orientations and the representative paragraph

The convention is consistent throughout:
D_J consists of minimal representatives of right cosets W/J, hence of
permutations whose values are increasing separately on the first r and last
m-r positions. The representative d_alpha is the minimum of P d_alpha J;
its inverse is the minimum of J d_alpha^-1 P. The given Gamma is the
positive lift of the transversal minimum gamma for permutations acting
right to left.

The length-additive paragraph is sufficient, rather than merely an
unsupported appeal to a double-coset theorem. Its inversion-count argument
can be unpacked as follows, and all of this is already conveyed by its two
sorts and its separation of inversion types:

1. Right multiplication by the unique sorting element of J makes each
   source part increasing. The number of inversions removed is exactly
   the sum of the within-part inversion counts, and equals that sorting
   element's length. The cross-part inversion count is invariant.
2. For the resulting shuffle, the selected set has alpha_i elements in
   B_i. There is a unique p in P taking the first alpha_i points of each
   block increasingly to the selected points and taking the other block
   points increasingly to their complement. This p is a minimal
   representative of P/K_alpha and the shuffle is p d_alpha.
3. In each block, inversions of p are exactly the cross-part inversions
   removed by bringing the selected points to the front. The remaining
   inversions are exactly the cross-part, cross-block inversions of
   d_alpha. Thus ell(w)=ell(p)+ell(d_alpha)+ell(j), with precisely the
   asserted orientations.

This establishes the representative facts used later, including the
minimality bound needed for inverse replacement. There is no missing
mathematical implication requiring a new lemma or source.

## Algebraic proof audit

* The relative-norm pair/fixed-coset dichotomy is proved directly for these
  shuffles. In a pair, the quadratic relation proves commutation of
  Y+T_sYT_s; in a fixed coset, the transported simple generator lies in J
  and commutes with a. Positive T_(d^-1), rather than an algebra inverse,
  is consistently used in this norm.
* In the collision lemma, the simple generators really are simple: the
  first alpha_i selected block entries are consecutive, and their
  preimages in the first source part are consecutive. Both products have
  additive length. After the length-additive p d_alpha j decomposition,
  a commutes with all of H_J, so the spectator factor creates no gap.
* Every term in Gamma^-1-T_(gamma^-1) has length strictly below
  ell(gamma). Since gamma^-1 is the minimum of the sole collision-free
  J--P double coset, all such terms are killed between a and e. This
  proves the inverse replacement without assuming it or using generic
  specialization.
* In the surviving component, d=u gamma has additive length and its
  inverse has the corresponding additive factorization. Each endpoint
  absorbs T_u or T_(u^-1), giving q^(2ell(u)). Enumerating the position of
  the selected element in each block gives precisely
  beta=product_i[ki]_(q²), with no missing factorial or antisymmetrizer
  normalization.
* Centrality then follows from X=beta^-1 eZe. No step assumes the
  centrality or ideal-generation conjecture being discussed.

## Exact computation and source-error claims

The computational claims match computations I actually completed:
all 35 double-coset commutators for k=(3,3,2) vanish over
Z[q,q^-1], and the stated norm-compression identity was separately checked
by explicitly summing the 56 minimal right-J representatives. At q=2,
(4,2,2), (3,3,3), and (2,2,2,2) were also checked completely. These were
exact computations, with module relations verified, and the manuscript
correctly calls them diagnostics rather than proof premises.

The normalization wording error attributed to CP Proposition 9.5(1) is
real in the read original HTML: a generator of a one-dimensional ideal
need only be a scalar multiple of a central idempotent. The explicit
1-s example satisfies the relevant hypotheses and verifies the stated
correction without undermining the source's centrality conclusion.

## Reading limits

I reviewed the manuscript's full algebraic proof and checked its CP/GP
normalizations against the previously read original HTML sections. I did
not independently reread Xiao's entire external diagram manuscript in this
review. The algebraic proof is self-contained given the conventional Hecke
PBW basis and does not depend on an unverified graphical identity; the
manuscript explicitly defines the coupon evaluations and proves the
needed identities algebraically. Literature novelty and Lean certification
are outside this review, and the manuscript keeps its Lean status separate.
