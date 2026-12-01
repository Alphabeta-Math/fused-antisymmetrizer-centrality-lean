# Centrality: elementary classical proof and relative-Hecke-norm proof

Written 1 December 2026. No Lean files or project repositories were modified. This report gives an English proof; it does not claim any new Lean declarations have compiled.

## Source identification and normalization

I read the HTML full text of Crampé–Poulain d’Andecy, arXiv:2001.11372v1, specifically §9, equation (40), Conjecture 9.3, and the proof of Proposition 9.4. The exact endpoint is centrality of AS_{k,N+1}(q) in H_{k,N+1}(q), so put r=N+1 and m=Σ_i k_i, with exactly r positive blocks. Equation (40) gives

Γ=T_{k1}⋯T_2 · T_{k1+k2}⋯T_3 ·⋯·T_{k1+⋯+k(r−1)}⋯T_r.

Their algebraic interpretation and Proposition 9.4 identify the element exactly as

X=e Γ a Γ^{-1}e,

a=Σ_{w∈S_r}(−q^{-1})^{ℓ(w)}T_w,

where e is the product of normalized q-symmetrizers of the r consecutive blocks. Here Γ^{-1} is the **algebra inverse**, not T_{γ^{-1}}. Stable primary locators:

- https://arxiv.org/html/2001.11372#S9.E40
- https://arxiv.org/html/2001.11372#S9.Thmthm3
- https://arxiv.org/html/2001.11372#S9.Thmthm4

The proof below works over C(q), and specializes to every nonzero complex q at which the block symmetrizers exist. It does not require the whole ambient Hecke algebra to remain semisimple.

## A complete q=1 proof

Let B_1,…,B_r partition {1,…,m}, with |B_i|=k_i>0. Set P=∏Sym(B_i), e=|P|^{-1}Σ_{p∈P}p. For an r-element subset T, write A_T=Σ_{w∈Sym(T)}sgn(w)w, extending permutations by the identity off T. Let T0 choose one point from each block, and z=eA_T0e.

Define C_r=Σ_{|T|=r}A_T. Conjugation by g∈S_m sends A_T to A_{gT}, so C_r is central in C[S_m].

If T contains distinct x,y in the same B_i, then t=(xy) lies in P∩Sym(T), et=e, and tA_T=−A_T. Consequently eA_Te=−eA_Te=0.

An r-element set meeting each of the r blocks at most once meets each exactly once. P acts transitively on those sets; for p∈P, eA_{pT0}e=epA_T0p^{-1}e=eA_T0e=z. There are ∏_i k_i such sets. Therefore

eC_re=(∏_i k_i)z.

The compression of a central element is central in eC[S_m]e: for y=eye, (eC_re)y=eC_ry=e y C_re=y(eC_re). Divide by ∏k_i. This proves the entire classical endpoint, for arbitrary positive block sizes.

## Complete q proof

Use (T_s−q)(T_s+q^{-1})=0, so T_s^{-1}=T_s−(q−q^{-1}). Let W=S_m and J=S_r×S_{m−r}, as a standard parabolic. Let D be minimal representatives for the left cosets J\W. Let γ be the permutation of Γ.

The desired exact identity is

e N_J^W(a)e = β X,

N_J^W(a)=Σ_{d∈D}T_{d^{-1}}aT_d,

β=∏_{i=1}^r(1+q²+⋯+q^{2(k_i−1)}).

The norm N_J^W(a) is central, and β is nonzero wherever the prescribed block symmetrizers exist. These two facts prove centrality of X. Details of every connection follow.

### 1. Centrality of the relative norm

For the normalized Hecke basis, the canonical trace τ(T_w)=δ_{w,1} satisfies τ(T_uT_{v^{-1}})=δ_{u,v}. Let E:H_W→H_J project onto the basis elements indexed by J. It is an H_J-bimodule map; this follows directly from the simple-generator multiplication rule and the fact that multiplication by J cannot move an element of W\J into J.

The left H_J-basis {T_d:d∈D} and right H_J-basis {T_{d^{-1}}:d∈D} are E-dual:

E(T_dT_{e^{-1}})=δ_{d,e}.

For completeness, pair the left side with T_j under τ_J. Since e is minimal on the left, T_{e^{-1}}T_j=T_{e^{-1}j}; hence the trace is nonzero precisely if d=j^{-1}e. Distinct minimal left representatives cannot satisfy this unless d=e and j=1. Nondegeneracy of τ_J proves the formula. Thus

x=Σ_d E(xT_{d^{-1}})T_d=Σ_d T_{d^{-1}}E(T_dx).

In H_W⊗_{H_J}H_W, put Ω=Σ_d T_{d^{-1}}⊗T_d. Using the second basis expansion in the first tensor factor, balancing, and then the first expansion in the second factor, one gets

hΩ=Σ_{d,e}T_{e^{-1}}⊗E(T_ehT_{d^{-1}})T_d=Σ_e T_{e^{-1}}⊗T_eh=Ωh.

Since a is central in H_J (it is the sign eigenvector in H_{S_r} and commutes with H_{S_{m−r}}), the map u⊗v↦uav is balanced. Applying it gives hN_J^W(a)=N_J^W(a)h. This proves the needed norm theorem directly, without importing a literature theorem.

### 2. The only surviving double coset

Double cosets J\W/P are classified by 2×r matrices with column sums k_i and first-row sum r. The first-row entry c_i counts selected points in block i. For a minimal double-coset representative d with c_i≥2, the standard intersection has a simple generator s in the first factor S_r transported to a simple generator t of P: sd=dt, with both products length-additive. Therefore

−q^{-1}aT_de=aT_sT_de=aT_dT_te=q aT_de,

so aT_de=0.

This cancellation is valid if any k_i≥2: the symmetrizer denominator for that block contains 1+q², so existence of e excludes q+q^{-1}=0. If every k_i=1, Γ=1 and the final claim is immediate; no such cancellation is needed.

For arbitrary w in that double coset, write w=u d v length-additively with u∈J and v∈P. Split u=u_1u_2 in S_r×S_{m−r}. Then aT_u=(−q^{-1})^{ℓ(u1)}T_{u2}a and T_ve=q^{ℓ(v)}e, so the same vanishing holds for aT_we.

Since Σc_i=r and there are exactly r columns, avoiding every c_i≥2 forces c_i=1 for every i. Thus there is exactly one surviving double coset. Its minimal representative is d0=γ^{-1}. Indeed γ sends 1,…,r, in order, to the first point of each block, and sends the remaining points in increasing order to the complement. This is precisely the ordered-matching minimal representative for the matrix with first row all ones.

### 3. Replacing the algebra inverse

For every reduced expression of γ, expanding T_s^{-1}=T_s−(q−q^{-1}) gives

Γ^{-1}=T_{γ^{-1}}+Σ_{ℓ(w)<ℓ(γ)}c_wT_w.

(The standard Hecke multiplication rule ensures every nonleading term has strictly smaller length; Bruhat triangularity is stronger than needed.) Every lower-length w lies outside the surviving double coset because γ^{-1} is its minimal representative. Step 2 therefore gives

a Γ^{-1}e = a T_{γ^{-1}}e.

In particular,

X=eT_γ aT_{γ^{-1}}e.

This is the essential distinction between the two different notions of inverse in the proof. It is an established equality after the indicated sandwich, not an equality of the unsandwiched braids.

### 4. Evaluating the compressed norm

All terms outside the surviving double coset vanish on the right by Step 2. Put K=P∩γJγ^{-1}=∏_i S_{k_i−1}. The minimal left-J representatives in Jγ^{-1}P are exactly d=γ^{-1}v, where v runs through the minimal representatives of K\P; lengths add. Thus

eT_{d^{-1}}aT_de = eT_{v^{-1}}T_γ aT_{γ^{-1}}T_ve = q^{2ℓ(v)}X.

Consequently eN_J^W(a)e=(Σ_{v∈K\P}q^{2ℓ(v)})X. The standard length generating function for S_k/S_{k−1} is 1+t+⋯+t^{k−1}. Since the blocks are disjoint,

Σ_{v∈K\P}q^{2ℓ(v)}=∏_i(1+q²+⋯+q^{2(k_i−1)})=β.

Finally the normalized symmetrizer denominator on S_{k_i} is Σ_{w∈S_ki}q^{2ℓ(w)}=∏_{j=1}^{k_i}(1+q²+⋯+q^{2(j−1)}). Existence of every block symmetrizer implies every factor of β is nonzero. Divide by β. As in the classical proof, compression of a central ambient element is central in the corner. This proves Conjecture 9.3 with the source's exact Γ and normalization.

## Exact use of the user's Mackey diagram theory

I read the supplied README and source/mackey-bimodules.tex §§7–8 (finite parabolics and their diagram identities). These results are useful infrastructure, but the centrality statement is a new application, not already a listed theorem.

- Proposition `prop:parabolic-double-cosets` classifies K\G/H by intersection-count matrices and gives ordered-matching representatives. It supplies exactly the 2×r matrix classification used in Step 2 at q=1.
- Theorem `thm:mackey-finite-parabolic` identifies the Mackey intersection as the product of symmetric groups on block intersections. For J vs P this is ∏_i(S_{c_i}×S_{k_i−c_i}). The sign/trivial incompatibility on any S_{c_i} with c_i≥2 kills that Mackey summand. The unique compatible matrix has c_i=1. This is the precise Mackey explanation of the surviving transversal.
- Corollary `cor:parabolic-bicategory` gives the appropriate tensor-composition setting. Its ordinary group-algebra bimodule construction and evaluated-map equality can represent the classical averaging/transfer calculation.
- The finite orbit-sum maps and induction/restriction cups and caps can present averaging and conjugate-sum transfer as maps after the concrete label eligibility conditions have been checked. The report does not claim that an arbitrary antisymmetrizer is already an eligible termwise-centralizing dot: the README expressly distinguishes whole-algebra intertwiners from labels whose supported group elements individually intertwine.
- An actual central element of C[S_m] is a bimodule endomorphism of the regular bimodule; its centrality provides the needed eligibility at that level. Moving it through an arbitrary P-corner endomorphism is justified by the algebra calculation, or by naturality after constructing the relevant natural transformation, not by an unproved diagram slide.
- The existing theory is for group algebras. It does **not** itself supply the Hecke Frobenius transfer, Hecke basis triangularity, or q-deformed Mackey multiplication. Those are independently proved above and would need separate Lean declarations for the all-q formalization.

The elementary class-sum proof is substantially shorter to formalize than importing the entire diagram theory. The generalized Mackey proof is the most direct conceptual bridge to the user's approach.

## Formalizable endpoints

A lean implementation can use the following exact local endpoints, with dependencies limited to elementary finite sums and the Hecke presentation/basis.

1. Group-algebra central class sum C_r; duplicate-block cancellation; P-transversal orbit count; identity eC_re=(∏k_i)eA_T0e; centrality of corner compression.
2. Hecke standard basis, parabolic length decompositions, canonical trace and E-dual relative bases; centrality of the relative norm on Z(H_J).
3. Matrix classification and unique sign/trivial compatible double coset; vanishing of aT_we outside it.
4. Inverse triangularity and the exact sandwich identity aΓ^{-1}e=aT_{γ^{-1}}e.
5. Relative norm compression formula with β; invertibility of β from symmetrizer denominators; final corner-centrality theorem.

No Capelli identity, Schur–Weyl duality, spectral computation, or unknown eigenvalue formula is needed.

## Independent checks and literature observations

A local exact-rational Python sparse-Hecke calculation at q=2 verified the inverse replacement for k=(2,2),(3,2),(2,2,2),(3,2,1),(2,3,2),(3,3,1),(3,2,2). It also verified the complete norm compression identity and centrality of the norm for k=(2,2),(2,2,2),(3,2,1),(3,2,2). The code is test.py in this directory. These are consistency checks; the general proof is Steps 1–4 above.

A minor source normalization error occurs in arXiv:2001.11372v1, proof of Proposition 9.5(1), HTML paragraph S9.SS2.p2: “a generator of a one-dimensional ideal in a semisimple algebra must be a (minimal) central idempotent.” It is instead a **nonzero scalar multiple** of a minimal central idempotent. Example: 2∈C generates the one-dimensional ideal C and satisfies 2²≠2. This does not affect their centrality conclusion and does not challenge Conjecture 9.3.

No counterexample to Conjecture 9.3 was found. The full proof here requires a normal mathematical review before being represented as a certified theorem; it is not a conditional proof contingent on an unproved centrality slide.
