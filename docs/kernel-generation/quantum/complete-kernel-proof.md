# Complete semisimple proof route for Crampé–Poulain d'Andecy Conjecture 9.2

**Assessment:** the proposed relative-norm route is correct. It proves Conjecture 9.2 in its entire original scope, once combined with the already proved compression identity. There is no missing nonvanishing step, no generic-specialization inference, and no need to assume the stronger 2026 generator-equality conjecture. The proof below supplies the character calculation, its normalization, and all the branching information actually needed. It is an English mathematical proof, not a new Lean verification or publication claim.

## 1. Exact statement and conventions

Let `k=(k_1,k_2,...)` be a nonincreasing sequence of positive integers. Let `N>=1`, put `r=N+1`, and let `n>=r`. Work over `K=C(q)` with q an indeterminate, or over `K=C` with q nonzero and q² not a nontrivial root of unity; q=1 and q=-1 are both allowed. These are exactly the parameter conditions used in CP §3.1 and §9. Write `A_n=H_{k,n}(q)` for the fused corner algebra and `I_n^N` for its Schur–Weyl kernel. Under the natural inclusion of the first r fused blocks, let `X=AS_{k,r}(q)` be the unnormalized fused antisymmetrizer of CP (39)-(40).

Then

`A_n X A_n = I_n^N`,

and consequently `A_n/(X) ≅ overline H_{k,n}^N(q)`. This is Conjecture 9.2. The n<=N part has zero kernel and requires no relation, as already observed by CP.

The ordering of k is required for propagation to later n, exactly as in the original source. The first-failure statement at r blocks does not require ordering. This proof makes no claim about kernel generation at arbitrary nonsemisimple parameters or over arbitrary commutative rings; those stronger parameters belong to the centrality theorem, not the original kernel-generation question.

Use the normalized Hecke generators

`T_i²=1+(q-q^-1)T_i`,

and standard basis `T_w`. For a group inverse `w^-1`, `T_{w^-1}` means the positive basis lift, **not** the algebra inverse `(T_w)^-1`. Every norm and trace-dual formula below uses the former.

## 2. The known compression identity, with exactly the needed factors

At the first failure level n=r put `m=k_1+...+k_r`, `H=H_m(q)`, and let `P=S_{k_1}×...×S_{k_r}` on consecutive blocks. Let e be its normalized q-symmetrizer; thus `A_r=eHe`. Let

`B=H_J=H_r(q)⊗H_{m-r}(q)`, `J=S_r×S_{m-r}`,

and let D be the minimal representatives of the right-J cosets dJ. Thus each d has increasing values on the first r letters and on their complement. Put

`a_r=Σ_{w∈S_r}(-q^-1)^{ell(w)}T_w`,
`Z=Σ_{d∈D} T_d a_r T_{d^-1}`,
`beta=∏_{i=1}^r[k_i]_{q²}`.

The established centrality/compression argument gives

`Z∈Z(H)`,   `eZe=beta X`.                                      (C)

Its normalization is important: there is no factor `r!`, no Schur element of the sign module left over, and no extra power of q. For reference, the compression argument is the following.

- A selected r-subset indexing d with at least two selected letters in a P-block gives zero after left multiplication by e and right multiplication by a_r: an intersecting simple generator is absorbed as q on e and as -q^-1 on a_r. The difference q+q^-1 is nonzero under the present hypotheses.
- Exactly the transversals selecting one point in each of the r blocks survive. Their representatives are `u gamma`, length-additively, with u independently moving the first point j_i positions in its block. Each contributes `q^{2Σj_i} eT_gamma a_r T_{gamma^-1}e`; the sum of these coefficients is beta.
- The minimum length of the surviving double coset kills the lower-length terms in `(T_gamma)^-1-T_{gamma^-1}` after the a_r,e sandwich. Thus that sandwich is exactly CP's algebra-inverse `X=eT_gamma a_r(T_gamma)^-1e`.

Centrality of Z is an elementary pair/fixed-coset calculation with each T_i, not a consequence of kernel generation. These are the previously established independent norm/compression results. All factors of beta are nonzero for the original q, so beta is invertible in K.

## 3. The canonical trace and its exact dual basis

Define `tau_m(T_w)=delta_{w,1}`. This is a nondegenerate symmetric trace for every q, not merely a generic one. Here is an elementary verification of the normalization required in this proof.

Give the standard basis the symmetric bilinear form `<T_x,T_y>=delta_{x,y}`. Each left multiplication operator L_i is self-adjoint for this form: it interchanges the pair of basis vectors indexed by w and s_iw with coefficient 1 in both directions, and has the correction q-q^-1 only on the longer vector's diagonal. Let * be the anti-involution fixing every T_i, so `T_w*=T_{w^-1}`. By multiplying self-adjoint operators,

`<a b,c>=<b,a* c>`.

Taking `a=T_x`, `b=T_{y^-1}`, `c=1` gives

`tau_m(T_x T_{y^-1})=delta_{x,y}`.                              (D)

Therefore the two tau-dual bases are exactly `{T_w}` and `{T_{w^-1}}`. In particular the trace pairing is nondegenerate. Also `tau_m(T_xT_y)=delta_{x,y^-1}=tau_m(T_yT_x)`, proving symmetry by bilinearity. There are no length-dependent q factors in (D).

For the parabolic B the restriction of tau_m is `tau_r⊗tau_{m-r}`, again directly from its standard basis. If `w=d u`, d∈D, u∈J, then lengths add, so

`T_w=T_d T_u`,   `T_{w^-1}=T_{u^-1}T_{d^-1}`.                  (E)

These are the coset orientations used below.

## 4. Split symmetric algebra calculation by matrix units

Let A be a finite-dimensional split semisimple K-algebra with nondegenerate symmetric trace tau. Write

`A≅⊕_lambda End_K(V_lambda)`,
`tau=Σ_lambda (1/s_lambda) Tr_{V_lambda}`.

This decomposition follows directly from the fact that every trace functional on a full matrix algebra is a scalar multiple of its ordinary matrix trace. Nondegeneracy forces every coefficient 1/s_lambda to be nonzero; thus `s_lambda∈K^×`. These are the Schur elements for the chosen canonical trace. No explicit hook product and no generic nonvanishing theorem are needed.

For any tau-dual bases x_j,y_j define

`C_A(f)=Σ_j x_j f y_j`.

This is basis independent: the tensor `Σ x_j⊗y_j` is the inverse of the trace pairing. On the lambda matrix block, matrix units `E_ab` have duals `s_lambda E_ba`; therefore

`C_A(f)|_{V_lambda}
 =s_lambda Σ_{a,b}E_ab f E_ba
 =s_lambda Tr_{V_lambda}(f) Id`.                               (M)

Now take A=H and B as in Section 2. Let e_mu^B be a primitive **central** B-idempotent, and choose a primitive matrix idempotent f_mu in its full matrix block (for example E_11). Let `m_{lambda,mu}` be the multiplicity of the simple B-module U_mu in `Res_B V_lambda`. Then `Tr_{V_lambda}(f_mu)=m_{lambda,mu}`: f_mu has rank one on each U_mu copy and rank zero on other B-simple summands.

By (M) inside B,

`C_B(f_mu)=s_mu^B e_mu^B`.

Using the dual bases and the additive coset factorization (E),

`C_H(f_mu)
 =Σ_{d,u} T_d T_u f_mu T_{u^-1}T_{d^-1}
 =Σ_d T_d C_B(f_mu)T_{d^-1}
 =s_mu^B Norm_B^H(e_mu^B)`.

Compare with (M) inside H. This proves the precise relative-norm formula

`Norm_B^H(e_mu^B)|_{V_lambda}
 =(s_lambda/s_mu^B)m_{lambda,mu} Id`.                           (N)

It also proves that this norm is central; here its centrality was already available from (C). By linearity, if c is central in B with scalar c_mu on U_mu, then

`Norm_B^H(c)|_{V_lambda}
 =s_lambda Σ_mu m_{lambda,mu} c_mu/s_mu^B Id`.                   (N')

This proof explicitly accounts for both matrix dimensions: choosing a rank-one f_mu is why no `dim U_mu` or `dim V_lambda` appears in the final scalar.

## 5. The sign normalization cancels exactly

Let epsilon=(1^r), the sign-labelled Hecke module with each T_i acting by -q^-1. On this one-dimensional module a_r acts by

`p_r=Σ_{w∈S_r}q^{-2ell(w)}`.

The two eigenrelations `T_i a_r=a_rT_i=-q^-1 a_r` show that a_r vanishes on every other simple H_r-module. Indeed, a nonzero image would contain a nonzero simultaneous sign-eigenvector, whose line is an H_r-submodule; irreducibility would force that whole simple module to be the sign module. Thus `a_r=p_r e_epsilon`.

The coefficient of T_1 in a_r is 1, so `tau_r(a_r)=1`. Since the sign block has dimension one and `tau_r(e_epsilon)=1/s_epsilon`, this gives

`p_r=s_epsilon`,   `a_r=s_epsilon e_epsilon`.

For `B=H_r⊗H_{m-r}`, its simple labels are `(alpha,nu)` and its Schur element is

`s^B_{alpha,nu}=s_alpha s_nu`,

because its trace is the tensor product of the two canonical traces. The scalar of `a_r⊗1` is s_epsilon on `(epsilon,nu)` and zero otherwise. Formula (N') therefore becomes

`Z|_{V_lambda}
 =s_lambda Σ_{nu⊢m-r} m_{lambda;(epsilon,nu)}/s_nu Id`.          (Z)

This is the proposed norm character formula, without any missing sign Schur factor or dimension. If one expresses the parabolic branching multiplicities by their usual Littlewood–Richardson notation, it reads `s_lambda Σ_nu c^lambda_{(1^r),nu}/s_nu`. The proof below establishes every multiplicity needed directly from CP's seminormal formulas, so the full general LR theorem is not an unverified prerequisite.

## 6. Only one branching constituent is relevant, and it occurs once

CP p.30, equations (31)-(32), explicitly proves for a decomposition m=r+(m-r) that

`Res_{H_r⊗H_{m-r}} V_lambda
 ≅ ⊕_{alpha⊢r, alpha⊂lambda} V_alpha⊗V_{lambda/alpha}`.         (B)

The skew space on the right has its standard-tableau seminormal basis. CP proves (B) by cutting the standard tableau into the entries 1,...,r and the remaining entries, and directly inspecting its generator formula (15). This is independent of all kernel conjectures.

If `ell(lambda)<r`, the column epsilon=(1^r) is not a subpartition, so no sign constituent occurs. Equation (Z) gives Z=0 on V_lambda.

If `ell(lambda)=r`, epsilon fits and is the only alpha that can supply the sign first factor. Removing this full first column leaves the skew diagram `lambda/(1^r)`. Translating every remaining box one place left gives the ordinary partition

`nu=lambda-(1^r)=(lambda_1-1,...,lambda_r-1)`,

with trailing zero parts omitted. This is a partition of m-r. Translation gives a bijection of standard tableaux and preserves every axial content difference. CP p.19 formula (16) for a Hecke generator depends only on that difference, so this bijection intertwines every spectator generator. Consequently

`V_{lambda/(1^r)}≅V_nu`.

CP p.20 states that V_nu is simple. Thus the sign component in (B) is exactly `V_epsilon⊗V_nu`, with multiplicity one, and every other `(epsilon,nu')` multiplicity is zero. For m=r this uses H_0=K and nu=empty, as defined by CP; there is no excluded empty-complement case.

This argument holds at every original q. Formula (16) has the q²=1 specializations expressly noted on CP p.19, and translating a diagram preserves its axial distances at those parameters as well. We are not deducing nonvanishing after specialization from generic nonvanishing.

Substituting these verified multiplicities into (Z),

`Z|_{V_lambda} = 0`                       if `ell(lambda)<r`,
`Z|_{V_lambda} = (s_lambda/s_nu) Id ≠0`    if `ell(lambda)=r`.     (S)

The inequality follows because both Schur elements are nonzero, not from the absence of cancellation in a potentially longer sum. We make no assertion that the sum in (Z) is nonzero for arbitrary lambda of length >r; those blocks do not occur in the corner under consideration.

## 7. Generation of the entire kernel at r fused blocks

CP p.28 Theorem 6.5(2) identifies the nonzero simple corner modules as

`W_{k,lambda}=eV_lambda`,
`lambda∈S_{k,r}={lambda⊢m : lambda>=k^ord}`,

and expressly notes that all these lambda have `ell(lambda)<=r`. This last fact also follows immediately by summing the dominance inequalities through the r-th row.

On such a corner module e is the identity. Equations (C) and (S) therefore show

`X|_{W_{k,lambda}} = 0`                       if `ell(lambda)<r`,
`X|_{W_{k,lambda}} = s_lambda/(beta s_nu) Id ≠0` if `ell(lambda)=r`.

By CP p.36 Theorem 8.3(1), the Schur–Weyl kernel at this first failure level is precisely

`I_r^N ≅ ⊕_{lambda∈S_{k,r}, ell(lambda)=r} End(W_{k,lambda})`.

In a split semisimple algebra, a central element whose scalar is nonzero exactly on these matrix blocks generates exactly their direct sum: multiply by the primitive central idempotent for a block and by the inverse scalar to recover the full block identity. Hence

`A_r X A_r=I_r^N`.                                             (G)

This proves the complete first-failure generation theorem, for all positive block sizes and every original q.

## 8. Propagation to all n>=r, retaining the sorted hypothesis

CP p.36 Theorem 8.3(3), with its proof on p.38, states that for decreasing k the forbidden vertices of the fused Bratteli chain are exactly those reached from

`S_min={mu∈S_{k,r} : ell(mu)=r}`.

The algebraic meaning is made explicit in CP Appendix A.4, p.49, under 'Algebraic description of the quotients A_n/I_n': a generator of the base ideal generates each later ideal after inclusion.

Here is the corresponding direct argument. Let U_lambda be any simple A_n-module. Its restriction to A_r contains W_{k,mu} precisely when the Bratteli diagram has a path from mu to lambda. By (G), X acts nontrivially on U_lambda exactly when such a path starts at some mu in S_min. By Theorem 8.3(3) this is equivalent to `ell(lambda)>N`. By Theorem 8.3(1), those are exactly the simple matrix blocks of I_n^N. In each full matrix block, every nonzero matrix generates the whole block as a two-sided ideal, so the included X generates I_n^N.

This proves Conjecture 9.2. It does not require X to remain central in A_n for n>r. The decreasing-order assumption is not dropped: CP p.38 Remark 8.4 explicitly exhibits why first-level generation need not propagate for an unsorted sequence.

## 9. Reading provenance and exact limits

The actual local PDF files read through their text extraction were:

- `sources/2001.11372.pdf`, SHA256 `f2b775d5b8e853a1efa7d81ed935e9bcf0e8098d034e489d7c3549cfc721fe8b`.
- `sources/2602.20861.pdf`, SHA256 `d75846ec0ddc4e11019ca849bc1b7791f381c7e6f6611f8c2ee227d6caac2390`.

CP PDF-page numbers equal its printed page numbers. Directly checked passages: §3.1 p.9 (presentation, standard basis, parameter/semisimplicity assumptions); §4.2 pp.18-20, especially (15)-(16) and simple modules; §6 Theorem 6.5 p.28 and its proof p.30, (31)-(32); §8 Theorem 8.3 p.36 and proof pp.37-38; §9 pp.40-42, especially (39)-(40), exact conjectures and base reduction; Appendix A.4 pp.48-49 and its explicit ideal-generation interpretation. The extracted files are retained as `CP.txt` and `GP.txt`. The derivation of canonical trace duality and matrix-unit norm coefficients is supplied locally above and does not rest on an unread citation for Schur elements. The full general LR branching theorem is not needed or claimed to have been source-audited.

The 2026 follow-up confirms that generator issues are formulated separately from centrality (Conjecture 6.11 and Remark 6.12 in §6.3.3); none of its generator conjectures is used as a supplier here.

This is an independent additional mathematical investigation. No project files, native state, published PDF, GitHub object or external messages were changed; no PR was created. The existing 33-endpoint centrality verification is not misrepresented as Lean certification of the new generation argument. To formally verify this extension one would still need exact declarations for symmetric trace/matrix-unit transfer, the necessary simple-module restriction and the sorted Bratteli propagation, plus their connection to the actual Hecke/corner objects.

## 10. Consulted-source issue dispositions

- The confirmed harmless CP proof-of-Proposition-9.5(1) wording error ('a generator' must itself be an idempotent) remains a scalar-normalization mistake: at q=1 in C[S_2], `(1-s)^2=2(1-s)`. Correct wording is 'a nonzero scalar multiple of a minimal central idempotent'. It does not affect this argument or CP's centrality conclusion.
- A second harmless CP typo is confirmed visually in the cached original PDF p.30, first line, continuing the n=1 proof of Theorem 6.5 from p.29: it says the semistandard tableau set consists of one element "if lambda != (k_1)" after already saying it is empty in that case. The second condition must be "lambda = (k_1)". For k_1=2, lambda=(1,1), the unique filling by two 1s violates strictness in the column, so the set is empty, disproving the mistyped one-element clause. The source explicitly states the correct iff immediately before, and Theorem 6.5 is unaffected. Rendering retained as `CP-p30.png`.
- No defect was found in the proposed new norm/eigenvalue/compression route. In particular the initially plausible extra sign-Schur or dimension factors cancel exactly as Sections 4-5 prove.
- The tempting inference 'generic nonzero implies every specialized q is nonzero' is not used. The actual all-parameter proof is nonzero Schur ratios together with the explicit all-parameter skew-tableau isomorphism.
