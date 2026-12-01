# Exact centrality computations and independent proof audit

No counterexample was found. This report records calculations actually performed
by the counterexamples assistant; it does not claim independent execution of
another assistant's code.

## Read sources and conventions

Read the downloaded arXiv HTML of Crampé–Poulain d'Andecy,
arXiv:2001.11372, §3.1, Remark 3.3, and §9 (including (38)–(40),
Conjectures 9.2–9.3, Proposition 9.4, and the opening of §9.2). Also read
arXiv:2602.20861, §6.3.3, Conjecture 6.11, Remark 6.12, and Proposition
6.13 with its proof. Copies are `original.html` and `followup.html`.

Use T_i^2=1+(q-q^-1)T_i. Let m=sum(k), r=len(k), P=product S_ki,
Q=sum_{p in P}q^ell(p)T_p, D=sum_{p in P}q^(2ell(p)), and e=Q/D.
The original antisymmetriser is unnormalised:
a_r=sum_{w in S_r}(-q^-1)^ell(w)T_w.
The tested element is X=e T_Gamma a_r (T_Gamma)^-1 e, where Gamma is
exactly (40), the product T_k1...T_2 T_(k1+k2)...T_3 ... .
In particular (T_Gamma)^-1 is an algebra inverse, not T_(Gamma^-1).

The original §3.1 assumes q nonzero and q² is not a nontrivial root of
unity, allowing q²=1. At other specialisations the corner construction
requires D≠0. Neither q=0 nor a zero symmetriser denominator is a
counterexample satisfying the original hypotheses.

## Completed computations

All computations below used exact Python Fraction arithmetic, not floating
point or modular arithmetic. Complete quadratic, braid, and distant
commutation relations were checked on every basis vector of the induced
module for every row.

| k | q | dim(eH_m) | dim(eH_me) = double cosets | commutators |
|---|---:|---:|---:|---|
| (3,3,2) | 1 | 560 | 35 | all zero |
| (3,3,2) | 2 | 560 | 35 | all zero |
| (4,2,2) | 1 | 420 | 26 | all zero |
| (4,2,2) | 2 | 420 | 26 | all zero |
| (3,3,3) | 2 | 1680 | 55 | all zero |
| (2,2,2,2) | 2 | 2520 | 282 | all zero |

Additionally, for k=(3,3,2), all 35 commutators were proved identically
zero by exact sparse Laurent-polynomial arithmetic over Z[q,q^-1]. All
Hecke module relations were verified over this same ring. This is a
finite-k generic-q identity, stronger than a finite list of specialisations.
It implies the same identity wherever the normalized e is defined for this k.

The tested X was nonzero. For k=(3,3,2), the computed cX in eH, c=D,
has 58 support entries at q=1 and 94 at q=2. Its coefficient at the
identity coset is D=72 and D=55125 respectively.

### Method and faithfulness

Basis vectors of eH are indexed by color words with ki copies of color i.
A word encodes the minimal representative d of the left coset P d:
replace successive occurrences of color i by successive elements in block i.
These eT_d are linearly independent because their PBW supports are disjoint
left P cosets. Right T_j acts by swapping distinct adjacent colors, adding
(q-q^-1) times the original word if the colors decrease; equal colors give
q times the original word. All these formulas were checked against the
Hecke defining relations as stated above.

Double cosets are the orbits of color words under permuting positions within
blocks. Sorting each block substring enumerates each orbit once. The
resulting eT_g e form a corner basis: each has nonzero support in its own
double coset, disjoint from the others (at q=1,2 all symmetrizer coefficients
are positive; generically this follows by PBW leading terms).

The algorithm starts with vector e and computes X(eT_g e)-(eT_g e)X.
It uses Q in place of right e in each multiplication, multiplying the
commutator by D². This nonzero scalar does not affect vanishing. An actual
corner element is zero iff its vector in eH is zero; no nonfaithful
representation shortcut is used.

Reproduce, for example:

    python3 /tmp/fused-centrality-tests/hecke_search.py --k 3,3,2 --q 2 --verify
    python3 /tmp/fused-centrality-tests/hecke_search.py --k 4,2,2 --q 2 --verify
    python3 /tmp/fused-centrality-tests/hecke_symbolic.py 3,3,2

Each JSON result is recorded in q*-exact-*.json or symbolic-332.json. The
symbolic transcript is symbolic-332.log.

## Independent skeptical audit of the proposed general norm argument

The root supplied the relative norm argument. I separately checked its
algebraic steps; none uses Conjecture 9.2 or assumes centrality of X.
Set J=S_r×S_(m-r), with a_r central in H_J. For minimal representatives d
of right J cosets define Z=sum_d T_d a_r T_(d^-1) (the last factor is the
positive PBW element, not an algebra inverse).

1. **Norm centrality is sound.** Under left multiplication by s_i the
   cosets either pair d, s_i d or are fixed with s_i d=d t for simple t in J.
   A paired contribution is Y+T_i Y T_i, which commutes with T_i by
   T_i²=1+(q-q^-1)T_i. In a fixed coset, T_t commutes with a_r, so its
   contribution commutes with T_i too.
2. **Collision vanishing is sound with its parameter condition.**
   P–J double cosets correspond to intersection counts
   alpha_i=|d({1,...,r})∩block_i|. If alpha_i≥2, the minimal double-coset
   representative intertwines a simple P generator with a simple generator
   in the S_r factor. The first has eigenvalue q on e and the second
   eigenvalue -q^-1 on a_r, forcing the sandwich to vanish when
   q+q^-1 is invertible. This applies to all other representatives after
   length-additive parabolic decomposition. Since all ki>0 and sum alpha_i=r,
   the only surviving count vector is (1,...,1).
3. **The scalar is sound.** The surviving right-J representatives are
   d=u Gamma, where u in P moves each block's first element to one chosen
   element of that block, preserving the order of the remaining elements.
   Length adds and ell(u)=sum(chosen position minus first position).
   Both ends absorb T_u, yielding weight q^(2ell(u)), whose sum is
   beta=product_i(1+q²+...+q^(2(ki-1))). Hence
   eZe=beta eT_Gamma a_r T_(Gamma^-1)e.
4. **Inverse replacement is sound with orientations as above.**
   (T_Gamma)^-1-T_(Gamma^-1) is supported on PBW elements of length
   <ell(Gamma). Gamma^-1 is the minimum-length representative of the
   unique transversal J–P double coset. Consequently every lower term is
   a collision double coset and is killed in a_r (.) e. This yields
   eZe=beta X.
5. **Parameter cancellation is sound.** Work in the Laurent ring localized
   at the block Poincare polynomials, or over C(q). beta is invertible
   there because each [ki]_(q²) divides the corresponding factorial.
   If some ki≥2, 1+q² also divides an inverted factor, so q+q^-1 is a unit.
   If all ki=1, e=1 and Gamma=1 and X=a_r is already central in H_r.
   The resulting rational identity specializes wherever D≠0, in particular
   throughout the original paper's hypotheses.

I separately implemented the norm sum over all binomial(8,3)=56 cosets and
verified the identity eZe=beta X for k=(3,3,2) over Z[q,q^-1]. At q=2,
beta=21²×5=2205. The script also checked norm commutation on the cyclic
vector e with every generator. See check_norm.py and norm-symbolic-332.log.
This is corroboration of the audit, not a replacement for its general steps.

The audit supports the general proof, provided its final presentation includes
the double-coset intertwining and length-additivity justifications. It found no
counterexample, false algebraic step, or circular dependence. Literature
novelty was not investigated by this assistant.
