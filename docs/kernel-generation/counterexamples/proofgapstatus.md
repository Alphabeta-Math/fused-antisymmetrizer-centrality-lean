# Independent kernel-generation skeptic report

**Status: no counterexample or mathematical gap found in the proposed full
Conjecture 9.2 route under the original semisimple hypotheses.** This conclusion
is based on the argument below, with finite tests serving as diagnostics only.
It is not a Lean certificate or an assertion about publication novelty.

## Scope and source reading

The target is CP arXiv:2001.11372, Conjecture 9.2, not merely Conjecture 9.3.
I read the original HTML §9 statement, its explicit reduction to n=N+1, and
Theorem 8.3, including item (3) and its proof. §9 assumes the sequence k is
positive and decreasing. The coefficient field is C(q), or C at nonzero q
with q² not a nontrivial root of unity, allowing q²=1. The split semisimple
Hecke representation theory, restriction multiplicities, and Schur elements
below are used only in this range.

The earlier independently checked compression identity is

    e Z e = beta X,
    beta = product_i [k_i]_(q²),
    X = e T_gamma a_r (T_gamma)^-1 e,
    Z = sum_(d minimal right W/J) T_d a_r T_(d^-1),
    J = S_r × S_(m-r), r=N+1, m=sum_(i=1)^r k_i.

The norm uses the positive PBW lift T_(d^-1). The definition of X uses the
algebra inverse (T_gamma)^-1. They are not interchangeable before the
sandwich. The existing centrality proof proves exactly the needed sandwich
replacement; the kernel argument must retain that distinction.

## 1. Relative norm formula with noncommutative B

Let A=H_m and B=H_r tensor H_l, l=m-r. Both have canonical symmetrizing
trace tau(T_w)=delta_(w,1). Its restriction to B is the product trace.
Write the trace decompositions

    tau_A = sum_lambda Tr_lambda / s^A_lambda,
    tau_B = sum_mu Tr_mu / s^B_mu.

Let e_mu be the primitive central idempotent of B, d_mu the dimension of its
simple module, and m_(lambda,mu) its multiplicity in restriction of V_lambda.
The exact norm formula is

    N_B^A(e_mu)|V_lambda = s^A_lambda * m_(lambda,mu) / s^B_mu.

In particular there is **no extra d_mu factor**. Here is a matrix-unit
proof that checks the noncommutative case explicitly.

For a symmetric split semisimple algebra C, define its full Casimir map
C_C(x)=sum_b b x b^vee using trace-dual bases. On a simple block with
trace Tr/s, the dual of E_ij is s E_ji. Therefore

    C_C(x)|V = s Tr_V(x) Id_V.

For minimal right-J representatives d, the PBW decomposition w=dj has
additive length. The trace-dual of T_d T_j is
T_(j^-1) T_(d^-1). Consequently grouping the full A Casimir by d gives

    C_A(x) = N_B^A(C_B(x)).

Taking x=e_mu gives C_B(e_mu)=s^B_mu d_mu e_mu. On V_lambda,
Tr_lambda(e_mu)=m_(lambda,mu) d_mu. Thus

    s^B_mu d_mu N_B^A(e_mu)|V_lambda
      = s^A_lambda m_(lambda,mu) d_mu Id.

Cancel the nonzero integer d_mu in the characteristic-zero field to obtain
the stated formula. This cancellation is legitimate in the original C(q)
and C settings. It should not be advertised as an arbitrary-ring proof.

The trace-duality fact used here is

    tau(T_u T_(v^-1)) = delta_(u,v),

which is valid in the balanced convention (T_i-q)(T_i+q^-1)=0.
It is not tau(T_u (T_v)^-1)=delta_(u,v). Already for H_2 at q=2,
tau(1*T_1^-1)=-3/2 rather than zero. The correct full norm of 1 from the
trivial parabolic to H_2 is 1+T_1², with eigenvalues 5 and 5/4; the false
algebra-inverse conjugation sum would give the constant 2.

## 2. Normalization of the unnormalised antisymmetrizer

Let epsilon=(1^r). Then

    a_r = sum_(w in S_r) (-q^-1)^ell(w) T_w
        = s_epsilon e_epsilon

in H_r. Indeed T_i a_r=-q^-1 a_r, so a_r belongs to the one-dimensional
sign block; tau(a_r)=1 identifies its eigenvalue as s_epsilon.
Equivalently s_epsilon=sum_(w in S_r)q^(-2ell(w)). No factorial, quantum
factorial, or extra power of q is missing.

Under the product trace,

    s^B_(epsilon,nu)=s_epsilon s_nu.

The eigenvalue of a_r tensor 1 on the B block (epsilon,nu) is s_epsilon,
and it is zero on all other blocks. By the norm formula its scalar on
V_lambda is therefore exactly

    z_lambda = s_lambda sum_(nu partition l)
      c^lambda_(epsilon,nu) / s_nu.

The sign Schur element cancels. The dimension of V_nu cancels in the
matrix-unit calculation; inserting it into this last sum would be an error.

## 3. Nonvanishing on every base-level kernel block

The standard semisimple Hecke restriction/Pieri rule has the same partition
multiplicities as the symmetric group. Thus
c^lambda_((1^r),nu)=1 exactly when lambda/nu is a vertical r-strip
(at most one removed box in each row), and is zero otherwise.

At the base level of r positive symmetric blocks, eV_lambda can be nonzero
only if lambda has at most r rows (CP Theorem 6.5; equivalently column-strict
semistandard tableaux on r symbols cannot have a column longer than r).
Consequently:

* If lambda has fewer than r rows, there is no vertical r-strip removal,
  so z_lambda=0.
* If lambda has exactly r rows, every row must lose one box. There is
  exactly one resulting partition, nu=lambda-(1^r), with trailing zeros
  removed. This is a valid partition and its Pieri coefficient is 1.
  Hence

      z_lambda=s_lambda/s_(lambda-(1^r)),
      X|eV_lambda=beta^-1 s_lambda/s_(lambda-(1^r)) Id.

  Every factor is nonzero in the original parameter range.
* Blocks with more than r rows do not occur in the corner.

Nonzero Schur elements do not require a positivity argument. A symmetrizing
trace on a split semisimple algebra has nonzero weight on each simple matrix
block, since otherwise its pairing would be degenerate on that block. Thus
all s_lambda and s_nu here are nonzero. For this Hecke family one can also
use the hook formula
s_lambda=q^(-2 n(lambda)) product_cells [hook(cell)]_(q²), whose factors
are nonzero at all original parameters, including q=±1.

Therefore the two-sided ideal generated by X in eH_m e is exactly the direct
sum of its simple blocks with r rows. CP Theorem 8.3(1) identifies this with
I^N_(k,r), because N=r-1. This establishes the base-level kernel-generation
statement, not just centrality or nonvanishing on one block.

## 4. Propagation to every n>N

CP Theorem 8.3(3) says, for the positive decreasing sequence assumed in §9,
that every kernel vertex at every later level is generated by the r-row
vertices at level r=N+1. Under the semisimple Wedderburn decomposition,
a two-sided ideal generated from a base ideal contains exactly the blocks
whose restrictions meet that base ideal. Thus the base-level equality above
propagates to I^N_(k,n) for every n>N. This is precisely the reduction the
authors explicitly state immediately after Conjecture 9.3.

The decreasing-sequence condition must remain in this propagation. CP
Remark 8.4 gives k=(1,1,1,3), N=2 as a counterexample to its removal:
the level-4 partition (2,2,2) cannot branch to the level-3 partition (1,1,1),
since the difference would put two added boxes in one column. Therefore a
claim for arbitrary unordered infinite sequences would require a different
generator statement and is not proved by this route. This is not a
counterexample to the actual §9 conjecture, which assumes decreasing k.

## 5. Independent exact tests actually completed

Program: `representation_check.py`, using only Python standard-library
Fractions. Results: `results.json`, transcript: `test.log`.

Cases: k=(2,2,1), r=3, m=5; k=(2,2,2), r=3, m=6; and k=(3,2), r=2,
m=5, each at q=1, q=2, and q=-1. For every partition lambda of m the program
constructs a rational seminormal irrep and checks:

1. Every quadratic, braid, and distant commutation relation.
2. The canonical trace formula on **all m! PBW elements**, using the hook
   Schur elements. This independently checks their normalization.
3. a_r²=s_sign a_r.
4. The relative norm's complete matrix equals the claimed scalar times Id.
5. The explicitly constructed original X uses the true algebra inverse of
   Gamma and satisfies eZe=beta X.
6. X=0 on shorter-row blocks; X equals the nonzero predicted scalar times e
   on every r-row block; and e=0 on all longer-row blocks.

A useful noncommutative-B check is m=6,r=3,lambda=(3,2,1),nu=(2,1).
Here the H_3 simple block nu has dimension 2. At q=1, the program obtains
s_lambda=45, s_nu=3, z_lambda=15, beta=8, and X scalar 15/8.
At q=2, it obtains s_lambda=150381/256, s_nu=21/4,
z_lambda=7161/64, beta=125, and X scalar 7161/8000.
An erroneous extra dimension factor would double both norm scalars and is
explicitly ruled out by these matrices.

The q=-1 checks also pass on every partition and every PBW basis element.
They check the partition-label convention at that boundary: the balanced
generators are the negatives of the q=1 symmetric-group generators, while
the usual quadratic parameter is Q=q²=1. Thus no unintended transpose or
sign twist enters the labelled Pieri rule.

These finite computations do not establish the general theorem. The
matrix-unit argument, Pieri uniqueness, and semisimple ideal/branching
argument above supply the general reasoning. Their standard representation
inputs must be cited or formalized precisely in any completed proof.

## Reading and certification limits

No repository was edited. No workflow was started and no PR or external
message was sent. I did not claim Lean verification of this kernel argument.
The earlier centrality project supplies its already-proved compression
identity; kernel generation additionally needs the semisimple representation,
trace, Pieri, and ideal-propagation connections identified above. No assumption
of kernel generation occurs in the derivation.
