# Independent audit: kernel generation from the relative norm

Date: 2 December 2026. Scope: Crampé–Poulain d’Andecy, arXiv:2001.11372v1, Conjecture 9.2 **under the positive decreasing-sequence hypotheses of §9**. No project files were modified, no PR was prepared or sent, and no new Lean certification is claimed.

**Audit conclusion:** the proposed semisimple relative-norm route closes the English kernel-generation argument in the original source scope. A prefix-tableau calculation replaces the general Littlewood–Richardson input entirely. The higher-level propagation is sufficient, but its printed proof contains incorrect intermediate wording; a complete repaired argument is given below rather than importing those steps unchanged. The already verified centrality/compression development supplies its existing exact identity, not certification of the new representation-theoretic and kernel-generation steps.

## 1. Exact source scope and statements read

I downloaded and read the original PDF and HTML, saved locally as `cp.pdf`, `cp.html`, and extracted texts. Page numbers below are printed/PDF page numbers of v1.

- Remark 3.3, p. 13: q is a nonzero complex number with q² not a nontrivial root of unity. The generic representation statements are over C(q). Thus q=1 and q=−1 are included. The weaker conditions that merely define the block projectors do **not** imply the semisimplicity used in this report.
- §4.2, p. 19, equations (15)–(16): actual seminormal matrices and irreducible classification. The sign representation has every generator acting by −q⁻¹.
- Theorem 6.5(2)–(3), p. 28 and following: visible corner blocks are W_{k,λ}=eV_λ for λ dominating the sorted content, their dimensions are Kostka numbers, and restriction along the fused chain removes a horizontal strip of size k_n.
- Proposition 7.1, p. 32: the blocks with exactly n rows are isomorphic as a sum of full matrix algebras to H_{k−1,n}; removal of the first column gives the shape correspondence and tableau multiplicity equality. This is a consistency check; its dimension comparison is not needed in the norm proof.
- Theorem 8.3(1), p. 36: the kernel consists exactly of visible blocks with length greater than N.
- Theorem 8.3(3), pp. 36–38: with decreasing k, the bad vertices at level r=N+1 generate all bad vertices at higher levels.
- §9 opening, p. 40: k contains no zeros and is already decreasing. Conjecture 9.2, p. 42, is stated in that section. Hence the sorted condition is part of the actual source scope.
- §9 equations (39)–(40), pp. 40–42, identify the actual generator as X=eΓa_rΓ⁻¹e, with a_r=Σ_{w∈S_r}(−q⁻¹)^ℓ(w)T_w. Γ⁻¹ here is the algebra inverse.
- The paragraph following Conjectures 9.2–9.3, p. 42, expressly reduces 9.2 to generation at level r, using Theorem 8.3(3).
- Appendix A.4, p. 49, “Algebraic description of the quotients”: a generator of the ideal at the sole generating level generates the higher ideals through the chain embeddings.

Stable source: https://arxiv.org/abs/2001.11372v1 and https://arxiv.org/html/2001.11372 . No unverified external Schur-element product formula or LR theorem is required below.

## 2. Elementary split-semisimple matrix lemmas

Let F be a field of characteristic zero. Let A be a finite-dimensional split semisimple F-algebra and τ a symmetrizing trace. Write

A ≅ ⊕_λ End_F(V_λ),   τ = Σ_λ s_λ⁻¹ tr_{V_λ}.

Each s_λ is a nonzero element of F. Indeed a trace on a full matrix block is a scalar multiple of matrix trace, and a zero scalar would put that entire block in the radical of the pairing τ(xy). This is the only nonvanishing fact about Schur elements needed here.

For any τ-dual bases (x_i),(y_i), put H_A(b)=Σ_i x_i b y_i. In the λ block, choose matrix units E_ab. Their duals are s_λ E_ba. Therefore

H_A(b)=Σ_λ s_λ tr_{V_λ}(b) f_λ,                                      (1)

where f_λ is the central primitive idempotent. In particular H_A(f_λ)=s_λ dim(V_λ) f_λ. This proves the Higman-trace formula directly, with no character orthogonality assumption.

A second elementary fact: if e²=e then

eAe ≅ ⊕_{λ:eV_λ≠0} End_F(eV_λ).

A central ambient element z acting by ζ_λ on V_λ compresses to an element acting by the **same scalar** ζ_λ on eV_λ. If a compressed element acts by a nonzero scalar exactly on a prescribed collection K of these blocks, its two-sided ideal is exactly their direct sum. In each block that nonzero scalar is invertible in F; zero blocks stay zero. This establishes the principal-ideal claim without an extra dimension argument.

The same support argument applies to a generator in a lower member of a semisimple tower after restricting a higher simple module. The generator need not remain central after embedding in the higher algebra.

## 3. The canonical Hecke trace and normalization

Use A=H_m(q), with (T_i−q)(T_i+q⁻¹)=0 and canonical trace τ_A(T_w)=δ_{w,1}. Its dual bases are T_w and T_{w⁻¹}. This remains true at every nonzero q.

For completeness, τ(T_sT_w)=τ(T_wT_s) follows directly from the standard multiplication rule, since an identity coefficient occurs only for w=s. Moving successive simple generators cyclically proves τ(xy)=τ(yx). Inducting on a reduced expression of u then proves τ(T_uT_{v⁻¹})=δ_{u,v}: after removing a left ascent s from u, the multiplication rule in the second argument gives the shorter Kronecker term and a possible descent term; the latter vanishes because it would make s both an ascent and a descent of the shorter u. Thus the pairing is nondegenerate, independently of semisimplicity.

At the source's permitted q, A and all its Young parabolic Hecke subalgebras are split semisimple. Over C this follows from the source's semisimple classification; over C(q), the same seminormal matrices and classification are defined over C(q). In particular, all relevant s_λ are nonzero. At q=±1 the group-algebra specialization is semisimple in characteristic zero and the same trace remains nondegenerate.

Put t=m−r and B=H_r(q)⊗H_t(q), with the first factor on the first r strands. The trace restriction is exactly τ_B=τ_r⊗τ_t, because the tensor standard basis is the standard basis of the corresponding parabolic subset. Hence the Schur element of V_μ⊗V_ν is s_μ s_ν.

Let s denote the column partition (1^r), and let f_s be its primitive central idempotent in H_r. The source's equation (19) states

a_r = α f_s,   α=Σ_{w∈S_r}q^{-2ℓ(w)}.

Its coefficient at 1 is τ_r(a_r)=1. Since dim(V_s)=1, τ_r(f_s)=s_s⁻¹, whence **α=s_s**. There is no missing quantum-factorial factor. In B,

a_r⊗1 = s_s Σ_ν f_s⊗f_ν.                                           (2)

The case t=0 uses H_0=F, empty partition ν=∅, dim(V_∅)=s_∅=1.

## 4. Exact relative-norm eigenvalue, without a Schur hook formula

Let D be the minimal representatives for the right cosets S_m/(S_r×S_t), and define

N(c)=Σ_{d∈D} T_d c T_{d⁻¹}.

This is exactly the norm in the verified compression identity. For every b∈B, the length-additive factorization w=d u, u∈S_r×S_t, gives

H_A(b)=N(H_B(b)).                                                    (3)

Indeed T_w=T_dT_u and T_{w⁻¹}=T_{u⁻¹}T_{d⁻¹}, so grouping the full Higman sum by d gives (3) term by term. Positive reversed lifts, rather than algebra inverses, are essential here and agree with the manuscript.

For central b, equation (1) gives H_B(b)=Euler_B b, where

Euler_B=Σ_{μ,ν}s_μs_ν dim(V_μ)dim(V_ν)(f_μ⊗f_ν).

Every coefficient is nonzero in F, so Euler_B is invertible. Therefore for c∈Z(B),

N(c)=H_A(Euler_B⁻¹c).                                                (4)

If c acts on V_μ⊗V_ν by c_{μν} and that simple appears in V_λ|_B with multiplicity m_{λ,μν}, equations (1) and (4) yield

N(c)|_{V_λ}=s_λ Σ_{μ,ν} m_{λ,μν} c_{μν}/(s_μs_ν).                   (5)

The dimensions cancel when taking the trace. For c=a_r⊗1, (2) reduces this to

N(a_r)|_{V_λ}=s_λ Σ_ν m_{λ,sν}/s_ν.                                 (6)

This independently verifies the proposed scalar formula and every normalization. Formula (6) is sometimes written using LR coefficients, but only the following direct special case is needed.

## 5. Prefix-tableau calculation of the entire needed sign part

This is simpler than a general Pieri/LR theorem and follows directly from CP's equation (16).

Fix λ⊢m and the seminormal basis indexed by standard tableaux of shape λ. The boxes occupied by the labels 1,…,r form a Young subdiagram μ⊂λ. Fix the positions of **all labels greater than r**. Varying the filling of μ by 1,…,r gives an H_r-stable subspace, because generators T_i, i<r, only exchange two prefix labels. Their coefficients are exactly those of the source's V_μ: the prefix boxes have the same row and column positions and therefore the same contents. Partitioning the entire basis by these fixed tail fillings gives an actual direct-sum decomposition into these V_μ.

By the source's irreducible classification, only μ=(1^r) carries the character T_i↦−q⁻¹. Consequently f_sV_λ is **exactly** the span of tableaux whose first r labels fill the first column, in increasing order.

- If ℓ(λ)<r, this span is zero.
- If ℓ(λ)=r, removing that filled first column leaves the ordinary partition ν=(λ_1−1,…,λ_r−1), with zeros discarded. Its cells are all shifted one column to the right relative to the ordinary diagram of ν. There is a bijection with standard ν-tableaux on labels r+1,…,m. Every spectator generator T_{r+i} fixes the filled first column and has exactly the matrix of T_i on V_ν: adding one to **every tail content** leaves all content differences unchanged. Hence, as a B-module,

f_sV_λ ≅ V_s⊗V_ν, with multiplicity exactly one.                       (7)

There are no other sign×spectator constituents in this case. Thus (6) gives

N(a_r)|_{V_λ} = 0                         if ℓ(λ)<r,
N(a_r)|_{V_λ} = s_λ/s_{λ−1^r} ≠0         if ℓ(λ)=r.                  (8)

The formula is valid at q=±1: interpret the source's [d]_q as its Laurent polynomial, so [d]_1=d and [d]_{−1}=(−1)^{d−1}d for every nonzero integer d. Denominators in (16) correspond to nonzero axial distances of consecutive labels; they do not vanish in characteristic zero at either specialization. At other permitted q, q² not a nontrivial root of unity makes every such [d]_q nonzero. No analytic continuation, generic specialization, positivity, or cancellation of several complex terms is used.

## 6. Kernel generation at exactly r blocks

Let e be the product of the block q-symmetrizers for k_1,…,k_r. The already verified compression result gives the exact equality

eN(a_r)e = βX,
β=∏_{i=1}^r(1+q²+⋯+q^{2(k_i−1)}),
X=eΓa_rΓ⁻¹e.                                                       (9)

Under the source parameter restrictions, β is nonzero. At q²=1 its value is ∏k_i; otherwise a vanishing geometric factor would make q² a nontrivial root of unity. Over C(q) it is a nonzero polynomial. Thus β is invertible in F.

Theorem 6.5 says that the visible corner labels satisfy λ≥sort(k_1,…,k_r), which in particular forces ℓ(λ)≤r. Apply (8) and the corner lemma to (9): on eV_λ,

X = 0                                            if ℓ(λ)<r,
X = β⁻¹(s_λ/s_{λ−1^r}) Id ≠0                    if ℓ(λ)=r.          (10)

By Theorem 8.3(1), when N=r−1 the latter are **exactly all the kernel blocks**. Therefore

(eH_me) X (eH_me) = I^N_{k,r}.

This argument proves the entire base-level kernel ideal, not merely membership, a lower bound, or a generic-parameter assertion. No assertion about N(a_r)'s eigenvalues on invisible λ with more than r rows is needed: several terms in (6) could appear there, but eV_λ=0.

## 7. Independently repaired propagation for decreasing positive k

Here is a complete repair of the combinatorial step behind Theorem 8.3(3), avoiding the incorrect printed row/prefix assertions.

Let n>r=N+1, k_1≥⋯≥k_n>0, and let λ⊢Σk_i be a visible shape with ℓ(λ)≥r. We need a visible predecessor μ⊢Σ_{i<n}k_i, with ℓ(μ)≥r and λ/μ a horizontal strip of k_n boxes. CP Lemma 6.2 constructs a greedy such predecessor before imposing the row bound. Write c=k_n. Its exact formula is as follows: let i be the last positive row index with λ_i≥c, and pad λ by zeros. Then

μ_a = λ_a                     for a<i,
μ_i = λ_i−c+λ_{i+1},
μ_a = λ_{a+1}                 for a>i.

In particular, for a<i its prefix sum is Σ_{b≤a}λ_b, and for a≥i it is Σ_{b≤a+1}λ_b−c. This also covers i=r, where μ_r=λ_r−c. No undefined last-row symbol is used: λ_{r+1}=0. The source additionally proves μ dominates the sorted first n−1 parts, so μ is a genuine visible predecessor.

If ℓ(λ)>r, every horizontal-strip predecessor has at least ℓ(λ)−1≥r rows, so this greedy predecessor works. Assume ℓ(λ)=r. If its greedy predecessor already has r rows, stop.

It remains to treat greedy μ with exactly r−1 rows. Define Δ_a=Σ_{i≤a}(λ_i−k_i), with Δ_0=0. Since n>r and the k_i are positive, Δ_r>0. Let j−1 be the last zero among Δ_0,…,Δ_{r−1}. Thus Δ_a>0 for j≤a≤r. Let j′ be the last row in the equal-row plateau beginning at row j. Since λ_j>k_j≥c, one has λ_{j′}>c. Because the greedy predecessor has lost its last row, j′<r.

The explicit formula in Lemma 6.2 gives

μ_{j′} ≥ λ_{j′+1}+1.                                                (11)

To see this, let i be the last row with λ_i≥c. Then j′≤i. If j′<i, μ_{j′}=λ_{j′}>λ_{j′+1}. If j′=i, μ_{j′}=λ_{j′}−c+λ_{j′+1}, and λ_{j′}>c proves (11). Thus **the first j′ rows need not be unchanged**; the bound (11) is the correct input.

Define μ~ by subtracting one box at the end of row j′ and adding one box as its new last row r. Inequality (11) preserves the partition and the interlacing μ~_a≥λ_{a+1}; the new last row has length 1≤λ_r. Thus μ~⊂λ and λ/μ~ remains a horizontal strip of size c. It has r rows.

The only prefix sums decreased by one are those with **j′≤a<r**. For these a, the greedy formula says

Σ_{i≤a} μ_i = Σ_{i≤a}λ_i
  or Σ_{i≤a+1}λ_i −c.

The first value exceeds Σ_{i≤a}k_i because Δ_a>0. The second exceeds it because Δ_{a+1}>0 and k_{a+1}≥c. Therefore every changed prefix had at least one unit of slack, and μ~ still dominates (k_1,…,k_{n−1}). All other prefixes are unchanged from μ. This proves the required predecessor with at least r rows.

Inductively, every visible bad λ at level n descends to a bad shape at level r. Conversely a descendant of a shape with r rows always has at least r rows. Therefore the bad shapes at level r generate exactly all bad shapes higher in the fused Bratteli diagram.

Now take X from (10) and embed it along the source's unital chain maps

x ↦ x⊗P_{k_{n+1}}.

Its action on a higher irreducible is nonzero exactly when that restriction contains one of its supported level-r simples. The preceding paragraph says this is exactly the bad-kernel set. The elementary semisimple support lemma therefore proves, for every n>N,

H_{k,n} X^{↑n} H_{k,n} = I^N_{k,n}.

The source's identification of X^{↑n} with the fused antisymmetrizer on the **first r ellipses** is exactly its §9 inclusion convention. Hence the quotient by AS_{k,N+1}(q)=0 is the required centralizer, proving Conjecture 9.2 in its actual scope. Centrality of X in larger algebras is neither asserted nor needed.

## 8. Source findings and corrected claims

All the following are verified against the original PDF, not inferred from generated proofs.

1. **Theorem 8.3(3), p. 38:** “the j′ first lines of μ are the same as the ones of λ” is an overstrong intermediate assertion. Counterexample under the theorem's full hypotheses: N=2, n=4, k=(3,2,2,2), λ=(4,4,1). The prescribed j=1,j′=2, c=2 and Lemma 6.2 greedy predecessor is μ=(4,3), so row j′ changes. Correct input: first j′−1 rows agree and inequality (11) holds. The repaired proof above preserves the theorem.
2. **Same proof, p. 38:** after moving a box from row j′ to row r, the source says prefix sums differ “only for a>j′.” Correct range is j′≤a<r. Concrete source-satisfying example: N=2,k=(1,1,1,1),λ=(2,1,1),j=j′=1, μ=(2,1), μ~=(1,1,1); prefix a=1 changes from 2 to 1. The proof must include a=j′ in its slack check. The repaired proof does so.
3. **Same proof:** stop immediately when the greedy predecessor already has r rows. This removes an unnecessary step and makes the last-row insertion argument precise. For example k=(5,3,1,1),λ=(5,3,2),N=2 gives μ=(5,3,1) with all r rows already present. This is a local proof clarification, not a counterexample to the theorem.
4. **Corollary 8.5 proof, p. 39:** “the ideal I^N_{k,n} is non-zero if and only if N>n” reverses the inequality. Correct: n>N. Example N=2,n=3,k=(1,1,1) has the nonzero sign-kernel block, although N>n is false. The corollary statement itself is correct.
5. **Proposition 9.5(1) proof:** a generator of a one-dimensional ideal is a nonzero scalar multiple of a minimal central idempotent, not necessarily itself idempotent. This is already recorded in the centrality manuscript; it does not affect the argument here.

6. **Proposition 6.1 proof, p. 25:** the claim that in an arbitrary standard tableau the two adjacent boxes of a column “must contain the numbers i and i+1” is false. Counterexample with full stated hypotheses: λ=(2,1), μ=∅, and tableau with top row (1,2), bottom row (3). The adjacent boxes in column 1 contain 1 and 3. The proposition's q-symmetrizer-vanishing conclusion remains true. Repair: choose **one** standard tableau in which an adjacent vertical pair has consecutive labels; a cover relation in a finite tableau poset admits a linear extension with that pair consecutive. This vector is killed by P_k. Along any standard-swap edge, equation (16) and P_k T_i=qP_k propagate zero because the coefficient of the swapped vector is nonzero. Lemma 4.5 connects all standard tableaux. Thus the entire skew module is killed. This local repair is independent of the prefix proof in §5 above and does not leave a new prerequisite gap in propagation.

Ordering is essential to propagation. CP Remark 8.4's actual pictured shape is **(3,2,1)** for k=(1,1,1,3),N=2. It is visible since (3,2,1) dominates sorted content (3,1,1,1). The only bad shape at level 3 is (1,1,1), and (3,2,1)/(1,1,1) adds two boxes in column 2, so there is no horizontal-strip edge. This confirms why the §9 sorted hypothesis cannot be dropped. My earlier fast message incorrectly identified that pictured shape as (2,2,2); that was corrected after inspecting the original TeX array.

## 9. Counterexample search and remaining certification boundary

`counterexample_search.py` checked 4,935 sorted propagation instances for n=4,5, parts in {1,2,3,4}, total size at most 18 and every relevant r≥3. It found no failure of the repaired predecessor construction. It found 215 instances contradicting the source's asserted first-j′-rows equality. Results and exact classical scalar illustrations are in `counterexample-search.json`. These finite checks support the explicit general proof; they are not premises of it.

No mathematical gap remains in the English route above. The new work still needing native formalization/verification consists of: split semisimple trace/matrix-block lemmas, the exact Higman-factorization connection, the prefix-tableau sign/spectator calculation, and semisimple tower support propagation (using the repaired combinatorics). Existing 9.3 certification supplies (9); it does not certify these additional results. This report alone therefore does not authorize a PR or claim a completed Lean proof of 9.2.
