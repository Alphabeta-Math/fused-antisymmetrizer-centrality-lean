# Full quantum relative-norm proof of Conjecture 9.3

## Statement and coefficient ring

Let `r>=1`, let `k_1,...,k_r>=1`, put `m=sum k_i`, `K=max k_i`, and let
`R=Z[q,q^{-1},[j]_{q^2}^{-1}:2<=j<=K]`, where `[j]_t=1+t+...+t^{j-1}`.
Let `H_m` be the type A Hecke algebra over R with generators `T_i`, braid relations,
and `T_i^2=1+(q-q^{-1})T_i`. Its standard basis is `T_w`.
Let `P=S_{k_1} x ... x S_{k_r}` on consecutive blocks `B_i`, and set

`e=(sum_{p in P} q^{length(p)} T_p)/(sum_{p in P}q^{2 length(p)})`.

Its denominator is `prod_i prod_{j=1}^{k_i}[j]_{q^2}`, a unit. Thus `e^2=e`,
and `e T_p=T_p e=q^{length(p)}e` for `p in P`.
Put `a=sum_{w in S_r}(-q^{-1})^{length(w)}T_w`, with `S_r` on the first r
letters. Let gamma send the first r letters increasingly to the first letter of
each B_i, and the remaining letters increasingly to all remaining positions.
Set `X=e T_gamma a (T_gamma)^{-1}e`.

**Theorem.** X is central in e H_m e. This holds over R, and therefore under
every specialization to a field for which q and every `[j]_{q^2}` (`j<=K`)
are nonzero. In particular it holds for all parameters permitted by the original
paper, and for every semisimple Hecke parameter. It also holds at allowed
nonsemisimple specializations. No representation-theoretic deformation argument
or claim about generation of an ideal is used.

For r=1, X=e is the corner identity. For K=1, gamma=1 and e=1, so X=a is
central in H_r, directly from `T_i a=a T_i=-q^{-1}a`. Below assume K>=2.
Then `q+q^{-1}=q^{-1}[2]_{q^2}` is a unit.

## 1. A central relative norm (elementary proof)

Let `Q=S_r x S_{m-r}` and let D be the minimal right Q-coset representatives
in S_m. Explicitly, for each r-subset A of `{1,...,m}`, `d_A` has increasing
values on `{1,...,r}` with image A, and increasing values on `{r+1,...,m}`.
The element a commutes with H_Q: it has eigenvalue `-q^{-1}` for the first
factor's simple generators, and the second factor has disjoint support.
Define

`Z=sum_{d in D} T_d a T_{d^{-1}}`.

Here **`T_{d^{-1}}` is a standard basis element, not the algebra inverse of T_d**.
We prove Z central using each simple generator `T_s` of H_m.

The action of the adjacent transposition s on r-subsets partitions D into fixed
points and pairs. A fixed point means both adjacent letters belong to A or both
belong to its complement. In this case `sd=dt` for a simple generator t of Q,
with both multiplication lengths additive. Thus
`T_s T_d=T_d T_t` and `T_{d^{-1}}T_s=T_t T_{d^{-1}}`. Since a commutes with T_t,
`T_d a T_{d^{-1}}` commutes with T_s.

For a pair take `d'=sd` with `length(d')=length(d)+1`. If
`Y=T_d a T_{d^{-1}}`, the pair contributes `Y+T_s Y T_s`. Put
`c=q-q^{-1}`. Its commutator with T_s is

`T_sY-YT_s + (1+cT_s)YT_s - T_sY(1+cT_s)=0`.

Every summand is covered, so Z commutes with every T_s and is central in H_m.
This proof is valid over the integral Laurent polynomial ring before localization.

## 2. The annihilation and minimal-length lemmas

For a composition `alpha=(alpha_1,...,alpha_r)` with `0<=alpha_i<=k_i` and
`sum alpha_i=r`, let `d_alpha` be the shuffle selecting the first alpha_i
letters in each block B_i.

Every permutation v factors `v=p d_alpha u`, where `p in P`, `u in Q`, with
`length(v)=length(p)+length(d_alpha)+length(u)`. One explicit construction:
right-sort the values in the first r positions and in the remaining positions
separately, obtaining `d_A`; then in each block use the unique shuffle p taking
the initial selected alpha_i letters, increasingly, to `A intersect B_i`, and the
remaining block letters increasingly to its complement. This gives
`d_A=p d_alpha`. Each sorting removes exactly its counted inversions, so both
factorizations have additive length. This is also the usual minimal parabolic
double-coset decomposition, here supplied explicitly.

If alpha_i>=2, choose consecutive letters t,t+1 among the initially selected
letters of that block. Their preimages under d_alpha are consecutive j,j+1 in
`{1,...,r}`. Therefore `s_t d_alpha=d_alpha s_j`, and both sides are
length-additive, whence `T_t T_{d_alpha}=T_{d_alpha}T_j`. Hence

`q e T_{d_alpha}a = e T_t T_{d_alpha}a
                    =e T_{d_alpha}T_j a
                    =-q^{-1}e T_{d_alpha}a`.

Invertibility of `q+q^{-1}` gives `e T_{d_alpha}a=0`. Since a commutes with H_Q,
the factorization above gives `e T_v a=0` for every v whose alpha has a part >=2.

There are exactly r blocks and r selected letters. Thus the sole remaining
alpha is `(1,...,1)`, whose minimal shuffle is gamma. In particular,

`length(v)<length(gamma) ==> e T_v a=0`.                         (L)

The standard anti-automorphism `T_w -> T_{w^{-1}}` fixes e and a. Consequently
(L) also gives `a T_v e=0` whenever `length(v)<length(gamma)`.

## 3. Replacing positive reversed lifts by algebra inverses

For a reduced expression gamma=`s_1 ... s_l`, expand
`(T_gamma)^{-1}=(T_{s_l}-c)...(T_{s_1}-c)`.
The full-length term is `T_{gamma^{-1}}`. Every other term involves at most l-1
simple generators, so after reduction to the standard basis every occurring
permutation has length <l. Thus (L) and its anti-image imply

`a ((T_gamma)^{-1}-T_{gamma^{-1}})e=0`.

In particular

`X=e T_gamma a T_{gamma^{-1}}e`.                                (I)

No use of bar invariance, Kazhdan-Lusztig theory, or generic specialization is
needed here. This supplies an elementary proof of the particular replacement
also available from arXiv:2602.20861, Proposition 6.13 and Remark 6.14.

## 4. Compressing the norm

Consider a summand `e T_d a T_{d^{-1}}e` of `eZe`, indexed by selected subset A.
If A contains at least two letters from some block, Section 2 kills it.
Otherwise A consists of one chosen letter from each block. If its chosen letter
has position `h_i` within B_i (`1<=h_i<=k_i`), then `d=p gamma`, where p is
the product of the block permutations with one-line description
`[h_i,1,2,...,h_i-1,h_i+1,...,k_i]`. This decomposition is length-additive,
`length(p)=sum_i(h_i-1)`, and

`e T_d a T_{d^{-1}}e
 =q^{2 length(p)} e T_gamma a T_{gamma^{-1}}e
 =q^{2 sum_i(h_i-1)} X`.

Summing independently over the choices h_i yields the exact identity

`eZe = beta X`,       `beta=prod_i [k_i]_{q^2}`.                 (N)

Each factor of beta is a unit in R. Since Z is central in H_m, its compression
eZe is central in eH_me: for y=eye,
`(eZe)y=eZy=e yZ=y(eZe)`. Equation (N) and invertibility of beta prove the theorem.

## Exact connection to the conjecture

In Crampé–Poulain d'Andecy, arXiv:2001.11372, Section 9, equations (39)-(40)
and the algebraic interpretation following (40), the fused antisymmetrizer
`AS_{k,r}(q)` identifies with exactly `e T_gamma a (T_gamma)^{-1}e`.
Taking `r=N+1` proves Conjecture 9.3 with its stated endpoint. The Section 9
ordering hypothesis on the positive k_i is unnecessary for this centrality proof.
The original parameter hypothesis is in Section 3.1 and Remark 3.3:
nonzero q with q^2 not a nontrivial root of unity, allowing q^2=1. Remark 3.3
also gives the block-factorial localization needed to define the corner more
generally. All such original parameters satisfy our unit hypotheses.

The 2026 follow-up, Guilhot–Poulain d'Andecy, arXiv:2602.20861v1 (24 February
2026), Section 6.3.3, Remark 6.12, still explicitly records centrality as a
conjecture. Its X differs from the above a-normalization by the scalar used
for `C^dagger_{w_r}`; centrality is unaffected. Proposition 6.13 and Remark 6.14
prove the positive/inverse crossing replacement used in (I), but our Section 3
provides it directly. None of Conjecture 6.11(a)-(c) is assumed.

## Role and limitation of the owner's Mackey diagram theory

Read: `/home/lazyinspirit/Projects/mackey-bimodule-diagrams-lean/README.md`, and the precise source passages in `source/mackey-bimodules.tex`: lines 330-453 (group-algebra bimodule category, trace and reverse cup), and lines 2869-2915 (finite-parabolic double-coset representatives and intersection formula).
The existing formal theory supplies general group-algebra bimodule diagram
semantics, induction/restriction, finite transfers, and Mackey decomposition;
it offers the conceptual classical specialization of the relative norm and
double-coset organization used here. Its documented dot/biset semantics involve
actual group elements and group algebras. The q-Hecke quadratic relation and
standard-basis deformation are additional structure, not supplied merely by
its q=1 specialization. Its source Proposition `prop:parabolic-double-cosets` gives the block-count classification specialized here to the two-column matrix `(alpha_i,k_i-alpha_i)`; the present proof adds the reduced-length and Hecke multiplication facts needed for the deformation. The quantum argument above establishes those identities
directly; a Lean proof must formalize Hecke basis multiplication, reduced-word
facts and the explicit shuffle combinatorics or import exact established Lean
suppliers. Existing group-algebra declarations alone do not close those endpoints.

## Computation and source reading limits

Downloaded the two complete HTML pages to this directory and read the exact
passages quoted above. `2001.html`, `2602.html` retain the retrieved source;
`2001.txt`, `2602.txt` are text extractions. No global literature novelty search
or Lean verification is claimed.

`check.py` independently computes in the exact integer-scaled Hecke standard
basis at q=2 for k=(2,2,2,2), m=8,r=4. It verifies the full norm is central,
checks (N) with beta=625 exactly, and separately finds zero commutators with
the three boundary corner generators. This computation supports debugging only;
the proof above handles all cases and does not rely on generation by those
generators. No repository files were changed, no workflow launched, and no
external message sent.

## Confirmed consulted-source wording error (does not affect centrality)

arXiv:2001.11372, proof of Proposition 9.5(1), says that a generator of a
one-dimensional ideal in a semisimple algebra must be a (minimal) central
idempotent. The correct conclusion is a nonzero scalar multiple of a minimal
central idempotent. Counterexample within its own case: q=1, N=1, k=(1,1),
`AS=1-s` in C[S_2] generates the one-dimensional sign ideal, but
`(1-s)^2=2(1-s) != 1-s`. Its centrality conclusion remains correct; normalize
by 1/2 to obtain the idempotent.
