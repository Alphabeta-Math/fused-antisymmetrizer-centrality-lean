# Project

## FullCentrality: Full centrality

Main result; pending.

### Article

Let $r=N+1\ge2$ and let $\mathbf k=(k_1,\ldots,k_r)$ be positive integers.
Put $m=\sum_i k_i$, $b_i=\sum_{j<i}k_j$, and
$B_i=\{b_i+1,\ldots,b_i+k_i\}$. The Young parabolic subgroup is
$P=\prod_i\mathfrak S(B_i)\le W=\mathfrak S_m$. Products of permutations act from
right to left. Their Coxeter length $\ell(w)$ is the number of inversions.

Let $R$ be a commutative unital ring and let $q\in R^\times$.
Write
\[
 [j]_{q^2}=1+q^2+\cdots+q^{2(j-1)},\qquad
 Q_P=\prod_{i=1}^r\prod_{j=1}^{k_i}[j]_{q^2}.
\]
We assume $Q_P$ is a unit. The Hecke algebra $\mathcal H_m=\mathcal H_m(R,q)$
has generators $T_1,\ldots,T_{m-1}$, the braid and distant-commutation
relations, and
\[
 (T_i-q)(T_i+q^{-1})=0,\qquad T_i^2=1+(q-q^{-1})T_i.\tag{1}
\]
The standard basis $\{T_w:w\in W\}$ and its multiplication rule are
used throughout:
\[
 T_sT_w=\begin{cases}T_{sw}&\ell(sw)=\ell(w)+1,\\
 T_{sw}+(q-q^{-1})T_w&\ell(sw)=\ell(w)-1.
 \end{cases}\tag{2}
\]
There is the analogous rule on the right. These are the conventional
Hecke presentation and standard basis in [1, \S3.1]; the
argument below does not assume any centrality or kernel theorem.

Set
\[
 e=Q_P^{-1}\sum_{p\in P}q^{\ell(p)}T_p.\tag{3}
\]
The usual two-term pairing in (2) gives $e^2=e$ and
$T_se=eT_s=qe$ for every simple generator of $P$.
Consequently $T_pe=eT_p=q^{\ell(p)}e$ for $p\in P$.
The fused algebra is the corner $e\mathcal H_m e$, with unit $e$.

Let $J=\mathfrak S_r\times\mathfrak S_{m-r}$ be the standard parabolic preserving
$\{1,\ldots,r\}$ and its complement. Define
\[
 a=a_r=\sum_{w\in\mathfrak S_r}(-q^{-1})^{\ell(w)}T_w.\tag{4}
\]
Pairing again gives $T_sa=aT_s=-q^{-1}a$ for simple $s\in\mathfrak S_r$.
It follows that $a$ is central in $\mathcal H_J$: its other factor has
generators distant from $T_1,\ldots,T_{r-1}$.

Let $\gamma$ send $1,\ldots,r$, in order, to $b_1+1,\ldots,b_r+1$,
and send the remaining points increasingly to the complement. Its
positive lift is
\[
 \Gamma=T_\gamma=
 (T_{k_1}\cdots T_2)
 (T_{k_1+k_2}\cdots T_3)\cdots
 (T_{k_1+\cdots+k_{r-1}}\cdots T_r).\tag{5}
\]
Empty products are $1$. The element in the conjecture is exactly
\[
 X=e\Gamma a\Gamma^{-1}e.\tag{6}
\]
Here $\Gamma^{-1}$ is the \emph{algebra inverse}. In general it differs
from the positive lift $T_{\gamma^{-1}}$.

Theorem 1.1 (Full centrality). Under the assumptions above, $X$ is central in $e\mathcal H_m e$.
In particular this proves [1, Conjecture 9.3] for every parameter
in its stated range, including $q^2=1$.

The original range is $q\in\mathbb C^\times$ with $q^2$ not a nontrivial root
of unity, together with the indeterminate case. Our assumption also
allows specializations for which $\mathcal H_m$ is not semisimple, provided
$Q_P$ remains invertible.

The argument proves centrality for arbitrary positive, unordered
block sizes at the level of exactly $r=N+1$ blocks. Centrality in
larger fused algebras is not asserted: that is not Conjecture 9.3.
Kernel generation in [1, Conjecture 9.2], or
[2, Conjecture 6.11(a)--(c)], is a separate assertion and is
not used or claimed here. The later paper still lists centrality
as conjectural in Remark 6.12.

[§1, pp. 1–2 (setup and Eqs. (1)–(6)); Theorem 1.1 (thm:centrality), p. 2; §7, p. 7 (scope)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: CentralRelativeNorm, ParabolicAntisymmetrizer, ExactParabolicCompression, BlockParameterUnits, ParabolicSymmetrizer, FusedAntisymmetrizerIdentification.

Existing repository dependencies: none.

Immediate external dependencies: CornerMembership (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/FullCentrality.lean), [compilation evidence](evidence/FullCentrality-compile.json).

## HeckeStandardBasisMultiplication: Hecke standard basis and multiplication

Main result; pending.

### Article

Let $R$ be a commutative unital ring and let $q\in R^\times$.
Write
\[
 [j]_{q^2}=1+q^2+\cdots+q^{2(j-1)},\qquad
 Q_P=\prod_{i=1}^r\prod_{j=1}^{k_i}[j]_{q^2}.
\]
We assume $Q_P$ is a unit. The Hecke algebra $\mathcal H_m=\mathcal H_m(R,q)$
has generators $T_1,\ldots,T_{m-1}$, the braid and distant-commutation
relations, and
\[
 (T_i-q)(T_i+q^{-1})=0,\qquad T_i^2=1+(q-q^{-1})T_i.\tag{1}
\]
The standard basis $\{T_w:w\in W\}$ and its multiplication rule are
used throughout:
\[
 T_sT_w=\begin{cases}T_{sw}&\ell(sw)=\ell(w)+1,\\
 T_{sw}+(q-q^{-1})T_w&\ell(sw)=\ell(w)-1.
 \end{cases}\tag{2}
\]
There is the analogous rule on the right. These are the conventional
Hecke presentation and standard basis in [1, \S3.1]; the
argument below does not assume any centrality or kernel theorem.

[§1, p. 1, Eqs. (1)–(2)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=1)

### Alphabeta Math

Let $(S,m)$, $W$, $\ell$ be as in [[def-hh-coxeter-matrix-word-group-and-length]]; let $R$, $v_s$, $H$, $T_s$ be as in [[def-hh-universal-coxeter-hecke-parameters-and-presentation]]; let $T_w$ for $w\in W$ and the spanning statement be as in [[lem-hh-reduced-word-independence-and-length-multiplication]]; and let $E$, $P_s$, $Q_s$ and $P_w$ be as in [[lem-hh-commuting-left-right-hecke-length-operators]].

2. **Standard basis.** $\{T_w:w\in W\}$ is an $R$-basis of $H$: it spans by [[lem-hh-reduced-word-independence-and-length-multiplication]] and is $R$-linearly independent. Hence $H$ is free as an $R$-module and every element of $H$ has a unique expansion $\sum_wa_wT_w$ with $a_w\in R$ and all but finitely many $a_w$ zero.

4. **Base change.** For every commutative ring $R'$ and every ring homomorphism $\varphi:R\to R'$, the scalar extension $R'\otimes_RH$ is, as an $R'$-algebra, canonically isomorphic to the quotient of the free associative $R'$-algebra on $(T_s)_{s\in S}$ by the two-sided ideal generated by the images under $\varphi$ of the relations (Q) and (B) of [[def-hh-universal-coxeter-hecke-parameters-and-presentation]], and it is free as an $R'$-module with basis $(1\otimes T_w)_{w\in W}$. No flatness or freeness of $R'$ over $R$ is assumed, and no torsion-freeness or semisimplicity of $H$ or of its specialisations is claimed.

[Statement, introductory hypotheses and parts 2 and 4 (standard basis and its specialization)](https://alphabetamath.cc/item/thm-hh-generic-coxeter-hecke-standard-basis)

### Lean statement

Translation source: article. The owner designates the new English manuscript as the original article. Its local TeX and matching PDF agree in §1, p. 1, equations (1)–(2). The type uses the native type-A quotient, reduced-word basis, right-to-left permutation multiplication and inversion length. The supplied defect-report URL returned HTTP 404, leaving any correction for this endpoint unverified. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md authorizes reuse of existing owner proofs and accepts kernel versions with compilation and axiom evidence. The endpoint check used the compiled native TauCeti declarations on Lean 4.36.0-rc2, with axiom dependencies propext, Classical.choice and Quot.sound. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=1 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects).

```lean
theorem HeckeStandardBasisMultiplication : ∀ (R : Type _) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let cs := TauCeti.permCoxeterSystem m
    let s := CoxeterSystem.simple cs
    let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let c : R := (q : R) - (↑(q⁻¹) : R)
    let length := fun w : Equiv.Perm (Fin m) =>
      Finset.card (Finset.filter
        (fun p : Fin m × Fin m => p.1 < p.2 ∧ w p.2 < w p.1) Finset.univ)
    (∀ i : Fin (m - 1),
      (T i - algebraMap R H (q : R)) * (T i + algebraMap R H (↑(q⁻¹) : R)) = 0 ∧
      T i ^ 2 = 1 + c • T i) ∧
    (∀ i j : Fin (m - 1), (i : Nat) + 1 = j ∨ (j : Nat) + 1 = i →
      T i * T j * T i = T j * T i * T j) ∧
    (∀ i j : Fin (m - 1), (i : Nat) + 2 ≤ j ∨ (j : Nat) + 2 ≤ i →
      T i * T j = T j * T i) ∧
    (∀ (A : Type _) [Ring A] [Algebra R A] (f : Fin (m - 1) → A),
      (∀ i, f i ^ 2 = 1 + c • f i) →
      (∀ i j : Fin (m - 1), (i : Nat) + 1 = j → f i * f j * f i = f j * f i * f j) →
      (∀ i j : Fin (m - 1), (i : Nat) + 2 ≤ j → f i * f j = f j * f i) →
      ∃! F : H →ₐ[R] A, ∀ i, F (T i) = f i) ∧
    (∃ b : Module.Basis (Equiv.Perm (Fin m)) R H, ∀ w, b w = Tw w) ∧
    (∀ word : List (Fin (m - 1)), CoxeterSystem.IsReduced cs word →
      Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
    (∀ (i : Fin (m - 1)) (w : Equiv.Perm (Fin m)),
      (length (s i * w) = length w + 1 → T i * Tw w = Tw (s i * w)) ∧
      (length (s i * w) + 1 = length w → T i * Tw w = Tw (s i * w) + c • Tw w) ∧
      (length (w * s i) = length w + 1 → Tw w * T i = Tw (w * s i)) ∧
      (length (w * s i) + 1 = length w → Tw w * T i = Tw (w * s i) + c • Tw w))
```

Immediate internal dependencies: TypeACoxeterPresentationAndLength.

Existing repository dependencies: none.

Immediate external dependencies: CoxeterHeckePresentation, CoxeterHeckeLift, HeckeQuadratic, HeckeUnitQuadratic, HeckeBraidRelation, HeckeBasis, HeckeBasisValues, HeckeFaithfulRegularRepresentation, HeckeSimpleLift, HeckeLeftAscentMultiplication, HeckeLeftDescentMultiplication, HeckeRightAscentMultiplication, HeckeRightDescentMultiplication (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/HeckeStandardBasisMultiplication.json), [proof](FusedCentrality/HeckeStandardBasisMultiplication.lean), [compilation evidence](evidence/HeckeStandardBasisMultiplication-compile.json).

## ParabolicSymmetrizer: Parabolic symmetrizer and corner unit

Main result; pending.

### Article

Set
\[
 e=Q_P^{-1}\sum_{p\in P}q^{\ell(p)}T_p.\tag{3}
\]
The usual two-term pairing in (2) gives $e^2=e$ and
$T_se=eT_s=qe$ for every simple generator of $P$.
Consequently $T_pe=eT_p=q^{\ell(p)}e$ for $p\in P$.
The fused algebra is the corner $e\mathcal H_m e$, with unit $e$.

[§1, p. 2, Eq. (3) and following paragraph](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, BlockParameterUnits, ParabolicHeckeSubalgebra.

Existing repository dependencies: none.

Immediate external dependencies: ParabolicReducedWords, IdempotentCorner (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/ParabolicSymmetrizer.lean), [compilation evidence](evidence/ParabolicSymmetrizer-compile.json).

## ParabolicAntisymmetrizer: Antisymmetrizer sign action and parabolic centrality

Main result; pending.

### Article

Let $J=\mathfrak S_r\times\mathfrak S_{m-r}$ be the standard parabolic preserving
$\{1,\ldots,r\}$ and its complement. Define
\[
 a=a_r=\sum_{w\in\mathfrak S_r}(-q^{-1})^{\ell(w)}T_w.\tag{4}
\]
Pairing again gives $T_sa=aT_s=-q^{-1}a$ for simple $s\in\mathfrak S_r$.
It follows that $a$ is central in $\mathcal H_J$: its other factor has
generators distant from $T_1,\ldots,T_{r-1}$.

[§1, p. 2, Eq. (4) and following paragraph](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, ParabolicHeckeSubalgebra.

Existing repository dependencies: none.

Immediate external dependencies: ParabolicReducedWords, AlgebraAdjoinInduction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/ParabolicAntisymmetrizer.lean), [compilation evidence](evidence/ParabolicAntisymmetrizer-compile.json).

## FusedAntisymmetrizerIdentification: Positive braid lift and the source fused antisymmetrizer

Main result; pending.

### Article

Let $\gamma$ send $1,\ldots,r$, in order, to $b_1+1,\ldots,b_r+1$,
and send the remaining points increasingly to the complement. Its
positive lift is
\[
 \Gamma=T_\gamma=
 (T_{k_1}\cdots T_2)
 (T_{k_1+k_2}\cdots T_3)\cdots
 (T_{k_1+\cdots+k_{r-1}}\cdots T_r).\tag{5}
\]
Empty products are $1$. The element in the conjecture is exactly
\[
 X=e\Gamma a\Gamma^{-1}e.\tag{6}
\]
Here $\Gamma^{-1}$ is the \emph{algebra inverse}. In general it differs
from the positive lift $T_{\gamma^{-1}}$.
The source identification is [1, \S9, algebraic interpretation,
(39)--(40), Proposition 9.4]. The later formulation
[2, Definition 6.8] uses a nonzero power of $q$ times the
normalization (4), which does not affect centrality.

[§1, p. 2, Eqs. (5)–(6) and their conventions](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, ParabolicSymmetrizer, ParabolicAntisymmetrizer, UniqueCollisionFreeDoubleCoset.

Existing repository dependencies: none.

Immediate external dependencies: HeckeReducedWordLift, HeckeLiftIsUnit (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/FusedAntisymmetrizerIdentification.lean), [compilation evidence](evidence/FusedAntisymmetrizerIdentification-compile.json).

## BlockParameterUnits: Units from the block denominators

Main result; pending.

### Article

Let $R$ be a commutative unital ring and let $q\in R^\times$.
Write
\[
 [j]_{q^2}=1+q^2+\cdots+q^{2(j-1)},\qquad
 Q_P=\prod_{i=1}^r\prod_{j=1}^{k_i}[j]_{q^2}.
\]
We assume $Q_P$ is a unit.

In a commutative ring, if a product is a
unit, each factor is a unit. Thus every $[k_i]_{q^2}$ is invertible.
If some $k_i\ge2$, then $1+q^2=[2]_{q^2}$ and
$q+q^{-1}=q^{-1}[2]_{q^2}$ are invertible as well.

[§1, pp. 1–2, definition of Q_P and unit consequences after Theorem 1.1](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The owner request designates the new English manuscript as the original source. The local TeX and matching PDF agree in §1, pp. 1–2, on the definition of Q_P and its unit consequences after Theorem 1.1. The supplied defect-report URL returned HTTP 404, so no correction for this endpoint could be verified from it. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=2 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects).

```lean
theorem BlockParameterUnits : ∀ (R : Type _) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
      (∀ (i : Fin r) (j : Nat), 1 ≤ j → j ≤ k i → IsUnit (qInteger j)) ∧
      (∀ i : Fin r, IsUnit (qInteger (k i))) ∧
      ((∃ i : Fin r, 2 ≤ k i) →
        IsUnit (1 + (q : R) ^ 2) ∧ IsUnit ((q : R) + (↑(q⁻¹) : R)))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: ProductOfUnits (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BlockParameterUnits.json), [proof](FusedCentrality/BlockParameterUnits.lean), [compilation evidence](evidence/BlockParameterUnits-compile.json).

## RegularInductionDotEvaluation: Termwise admissible regular-induction dots and finite sums

Main result; pending.

### Article

We use the conventions of Xiao [3, \S\S1.2,2,3.1,7]:
regions carry the acting groups, an upward strand
$\mathsf I^{G,H}_{\bar\alpha}$ denotes an induction bimodule, a downward
strand denotes restriction, horizontal juxtaposition balances over
the middle algebra, and vertical stacking is read bottom to top.
All displayed diagram identities mean equality of evaluated maps,
not equality of raw planar shapes.

Every actual group-element dot in this proof is admissible term by
term. For example a dot on $\mathsf I^{W,1}_{\overline1}$ may carry any
element $g\in W$, since the source group is trivial. Its evaluation is
$x\mapsto xg$. Hence at $q=1$ the following finite scoped sum is an
admissible expression for right multiplication by $a_r$:
\[
 \sum_{w\in\mathfrak S_r}\operatorname{sgn}(w)\,
 \regularstrand{w}.
\]
Averaging over $P$ is the analogous sum
$|P|^{-1}\sum_{p\in P}$ of $p$-dotted strands. Each product in this
paper can therefore be expanded into ordered, stacked admissible dots.
We never place the antisymmetrizer as an ordinary dot on a $J$-labelled
strand: its individual terms need not centralize $J$.

For readability we use rectangular \emph{coupons} for explicitly
defined composites or sums. A coupon is an abbreviation with a given
evaluation, not a new dot or an additional diagrammatic axiom.
In particular the $e$-coupon is an averaging idempotent; using its
image is the standard splitting of that idempotent in the bimodule
category. For $q\ne1$, the same bimodule diagrams are interpreted
over the parabolic Hecke subalgebras. A braid lift $T_w$ is a
Hecke-operator coupon, not a group-element dot. We impose only the
explicit Hecke relations (1)--(2).

[§2, pp. 2–3, regular-strand display and its dot and coupon conventions](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, ParabolicSymmetrizer, ParabolicAntisymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: GroupAlgebraBasisProduct, RightMultiplicationLinearMap (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/RegularInductionDotEvaluation.lean), [compilation evidence](evidence/RegularInductionDotEvaluation-compile.json).

## TypedHeckeCurlEvaluation: Bimodule typing and evaluation of the Hecke curl

Main result; pending.

### Article

The right curl of [3, \S3.1] evaluates, for a centralizing
algebra label $c$, to a conjugate-sum transfer. This is the
whole-algebra centralizing-label formula in that section, with the
label expanded as a finite sum when necessary. Its Hecke counterpart
has the evaluation
\[
 Z=\mathcal N_J^W(a)=\sum_{d\in D_J}T_d aT_{d^{-1}},\tag{7}
\]
where $D_J$ consists of minimal representatives of the right cosets
$W/J$. The positive reversed lift in (7) is the dual-basis
leg of the cup, not the algebra inverse. We prove the centrality of
this evaluated curl directly in Section~3; no
Hecke deformation of a graphical slide is assumed.

Here is its precise typing. Put $H=\mathcal H_m$, $B=\mathcal H_J$ and
$\Omega=\sum_{d\in D_J}T_d\otimes T_{d^{-1}}\in H\otimes_BH$.
The reverse cup is $\widetilde\eta:H\to H\otimes_BH$,
$h\mapsto h\Omega$. The insertion coupon is
$C_a(u\otimes v)=ua\otimes v$; it is balanced because $a\in Z(B)$.
The multiplication cap is $\mu:H\otimes_BH\to H$, $u\otimes v\mapsto uv$.
All three are $H$--$H$ bimodule maps. For the cup, the calculation
in Lemma~3.1, performed in $H\otimes_BH$ instead of
after multiplication, proves $h\Omega=\Omega h$: a paired contribution
is $U+(T_s\otimes1)U(1\otimes T_s)$ and the quadratic relation
cancels its commutator; in a fixed coset, the intervening $T_t$
moves across the balanced tensor. The other two map properties
follow from the displayed formulas. Thus
$\mu C_a\widetilde\eta(h)=hZ$ is the evaluated curl, with no
centrality assumption hidden in its typing.

[§2, p. 3, Eq. (7), the right-curl figure, and the paragraph giving its precise typing](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, ParabolicAntisymmetrizer, RightCosetShuffleDichotomy, ParabolicHeckeSubalgebra, BalancedTensorUniversalProperty.

Existing repository dependencies: none.

Immediate external dependencies: HeckeQuadratic, HeckeGeneratorsAdjoin, AlgebraAdjoinInduction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/TypedHeckeCurlEvaluation.lean), [compilation evidence](evidence/TypedHeckeCurlEvaluation-compile.json).

## ParabolicDoubleCosetMatrices: Parabolic double-coset matrices and block intersections

Main result; pending.

### Article

The substantive use of the parabolic theory is its Mackey resolution:
the $P$--$J$ region of the curl decomposes by the intersection-count
matrix
\[
 \begin{pmatrix}
 \alpha_1&\cdots&\alpha_r\\
 k_1-\alpha_1&\cdots&k_r-\alpha_r
 \end{pmatrix},\quad
 0\le\alpha_i\le k_i,\quad\sum_i\alpha_i=r.\tag{8}
\]
This is the transpose of Xiao's block-count matrix for $P\backslash W/J$;
it has exactly Xiao's ordered-tableau representatives and
block-intersection groups [3, \S7.2, Proposition ``Double coset
representatives''; \S7.4, finite-parabolic Mackey theorem].
The intersection group in a summand is
$\prod_i(\mathfrak S_{\alpha_i}\times\mathfrak S_{k_i-\alpha_i})$.

Here $K_\alpha=P\cap d_\alpha Jd_\alpha^{-1}$.

For a count vector $\alpha$ as in
(8), let $d_\alpha$ send $1,\ldots,r$ increasingly
to the first $\alpha_i$ points in each $B_i$, and send the remaining
points increasingly to the complement. It is the minimal element
of its $P$--$J$ double coset.

[§2, pp. 3–4, Eq. (8) and the definition of K_α; §4, pp. 4–5, definition of d_α](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §2, pp. 3–4, Eq. (8) and the definition of K_α, and in §4, pp. 4–5, on the increasing representative and its minimum length. The Lean type records the 2 × r matrix by its first row and reconstructs the second row by subtraction. The zero-based contiguous block coordinates preserve the manuscript’s block order and the Coxeter length is the inversion count. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s compiled Lean results. The local Lean 4.36.0-rc2 check used Mathlib.GroupTheory.DoubleCoset and confirmed that the owner’s ParabolicOrbitTableClassification pair-table clause specializes to margins k and (r, m − r). The supplied defect-report URL returned HTTP 404, so no correction for this endpoint could be verified there. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=3 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects).

```lean
theorem ParabolicDoubleCosetMatrices : ∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    let entry := fun (α : Counts) (j : Fin 2) (i : Fin r) =>
      if j = 0 then α.val i else k i - α.val i
    let selected := fun (α : Counts) (i : Fin r) =>
      Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
    ∃ classify : Equiv (DoubleCoset.Quotient (P : Set W) (J : Set W)) Counts,
      (∀ (w : W) (j : Fin 2) (i : Fin r),
        entry (classify (DoubleCoset.mk P J w)) j i =
          Finset.card (B i ∩ Finset.map (Equiv.toEmbedding w) (A j))) ∧
      ∀ α : Counts, ∃ d : W,
        DoubleCoset.mk P J d = Equiv.symm classify α ∧
        (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) ∧
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected α i ∧
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected α i) ∧
        (∀ w : W, DoubleCoset.mk P J w = DoubleCoset.mk P J d →
          length d ≤ length w ∧ (length w = length d → w = d)) ∧
        let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J
        K = TauCeti.fiberSubgroup (fun x : Fin m => (block x, part (Equiv.symm d x))) ∧
        Nonempty (MulEquiv (↥K)
          (∀ i : Fin r, Equiv.Perm (Fin (α.val i)) × Equiv.Perm (Fin (k i - α.val i))))
```

Immediate internal dependencies: TypeACoxeterPresentationAndLength.

Existing repository dependencies: none.

Immediate external dependencies: DoubleCosetEquality (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicDoubleCosetMatrices.json), [proof](FusedCentrality/ParabolicDoubleCosetMatrices.lean), [compilation evidence](evidence/ParabolicDoubleCosetMatrices-compile.json).

## ClassicalParabolicMackeyDecomposition: Classical parabolic Mackey bimodule decomposition

Main result; pending.

### Article

Here $K_\alpha=P\cap d_\alpha Jd_\alpha^{-1}$. Both sides have the
same $P$--$J$ boundary. Explicitly the identity is
\[
 \mathsf D^{P,W}_{\overline1}\otimes_{\mathcal H_m}\mathsf I^{W,J}_{\overline1}
 \cong\bigoplus_\alpha
 \mathsf I^{P,K_\alpha}_{\overline1}\otimes_{\mathcal H_{K_\alpha}}
 \mathsf D^{K_\alpha,J}_{\overline{d_\alpha^{-1}}}
 \quad(q=1).
\]
The right conjugation embedding is $k\mapsto d_\alpha^{-1}kd_\alpha$.

[§2, p. 4, the P–J diagram and its explicitly typed isomorphism (q = 1)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: ParabolicDoubleCosetMatrices, ParabolicHeckeSubalgebra, BalancedTensorUniversalProperty.

Existing repository dependencies: none.

Immediate external dependencies: GroupAlgebraBasisProduct, DoubleCosetEquality (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/ClassicalParabolicMackeyDecomposition.lean), [compilation evidence](evidence/ClassicalParabolicMackeyDecomposition-compile.json).

## ClosedMackeyComponentEvaluation: Evaluations of the closed Mackey components

Main result; pending.

### Article

Closing these summands with the typed
cup, $a$ insertion, cap and the $e$ projectors gives endomorphism
coupons $\mathcal M_\alpha$ on the single regular induction strand.
Their exact evaluations are right multiplication by
\[
 \sum_{d\in D_J\cap Pd_\alpha J}eT_daT_{d^{-1}}e.
\]
Consequently $R_{eZe}=\sum_\alpha\mathcal M_\alpha$ has one fixed
boundary throughout. We will prove that its evaluation is
$\beta R_X$, where $\beta=\prod_i[k_i]_{q^2}$.

[§2, p. 4, paragraph after the P–J isomorphism; Eq. (7), p. 3; Proposition 5.1, p. 6, for the total evaluation](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: TypedHeckeCurlEvaluation, ParabolicLengthAdditiveDecomposition, ParabolicSymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: RightMultiplicationLinearMap (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/ClosedMackeyComponentEvaluation.lean), [compilation evidence](evidence/ClosedMackeyComponentEvaluation-compile.json).

## CentralRelativeNorm: Central relative norm

Main result; pending.

### Article

Lemma 3.1 (Central relative norm). If $c\in\mathcal H_J$ commutes with $\mathcal H_J$, then
$\mathcal N_J^W(c)=\sum_{d\in D_J}T_dcT_{d^{-1}}$ commutes with every
element of $\mathcal H_m$.

where $D_J$ consists of minimal representatives of the right cosets
$W/J$. The positive reversed lift in (7) is the dual-basis
leg of the cup, not the algebra inverse.

[§3, Lemma 3.1 (lem:norm), p. 4; D_J and positive reversed lift in §2, Eq. (7), p. 3](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, RightCosetShuffleDichotomy, ParabolicHeckeSubalgebra.

Existing repository dependencies: none.

Immediate external dependencies: HeckeQuadratic, HeckeGeneratorsAdjoin, AlgebraAdjoinInduction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/CentralRelativeNorm.lean), [compilation evidence](evidence/CentralRelativeNorm-compile.json).

## RightCosetShuffleDichotomy: Minimal right-coset shuffles and the pair/fixed-coset dichotomy

Main result; pending.

### Article

Fix a simple transposition $s$ of $W$. A minimal representative
$d\in D_J$ is a shuffle: its values are increasing separately on
$1,\ldots,r$ and on $r+1,\ldots,m$.
If $s$ exchanges values $i,i+1$ belonging to different parts of this
shuffle, then $sd\in D_J$, and $d,sd$ form a pair. If they belong to
the same part, those two consecutive values occur in consecutive
positions of that part, so $sd=dt$ for a simple $t\in J$;
$\ell(sd)=\ell(dt)=\ell(d)+1$. This proves the required
pair/fixed-coset dichotomy directly.

[§3, p. 4, first paragraph of the proof of Lemma 3.1](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and PDF agree on the selected result in §3, p. 4, at the start of the proof of Lemma 3.1. The type retains r = N + 1 and m = ∑ kᵢ from §1 and uses zero-based positions, right-to-left composition, and TauCeti minimal representatives of cosets dJ. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s Lean proofs and accepts compilation and axiom evidence from any Lean kernel version. The supplied defect-report URL returned HTTP 404, so the report and any correction for this endpoint could not be verified. The type elaborated on the pinned Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=4 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects).

```lean
theorem RightCosetShuffleDichotomy : ∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ b : Fin r, 0 < k b),
    let m := Finset.sum Finset.univ k
    let cs := TauCeti.permCoxeterSystem m
    let samePart : Fin m → Fin m → Prop := fun x y => (Fin.val x < r ↔ Fin.val y < r)
    let J : Set (Fin (m - 1)) := {j |
      samePart (TauCeti.BraidGroup.strand j) (TauCeti.BraidGroup.strandSucc j)}
    let D := CoxeterSystem.IsMinimalCosetRep cs J
    ∀ (i : Fin (m - 1)) (d : Equiv.Perm (Fin m)), D d →
      let s := CoxeterSystem.simple cs i
      let a := TauCeti.BraidGroup.strand i
      let b := TauCeti.BraidGroup.strandSucc i
      (∀ (x y : Fin m), x < y → samePart x y → d x < d y) ∧
      (¬ samePart (Equiv.symm d a) (Equiv.symm d b) →
        D (s * d) ∧ s * d ≠ d ∧ s * (s * d) = d) ∧
      (samePart (Equiv.symm d a) (Equiv.symm d b) →
        ∃ j ∈ J,
          let t := CoxeterSystem.simple cs j
          d (TauCeti.BraidGroup.strand j) = a ∧
          d (TauCeti.BraidGroup.strandSucc j) = b ∧
          s * d = d * t ∧
          CoxeterSystem.length cs (s * d) = CoxeterSystem.length cs (d * t) ∧
          CoxeterSystem.length cs (d * t) = CoxeterSystem.length cs d + 1)
```

Immediate internal dependencies: TypeACoxeterPresentationAndLength, ParabolicMinimalRepresentatives.

Existing repository dependencies: none.

Immediate external dependencies: MinimalCosetSimpleDichotomy, MinimalRepresentativeDescents (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RightCosetShuffleDichotomy.json), [proof](FusedCentrality/RightCosetShuffleDichotomy.lean), [compilation evidence](evidence/RightCosetShuffleDichotomy-compile.json).

## ParabolicLengthAdditiveDecomposition: Length-additive parabolic decomposition and minimal representatives

Main result; pending.

### Article

At $q\ne1$ we use the length-additive parabolic Hecke bimodule
decomposition proved in Section~4; the same drawing
records its boundary regions.

We spell out the representative facts needed for the diagrammatic
decomposition. The simple generators of $P$ exchange consecutive
points within a block. For a count vector $\alpha$ as in
(8), let $d_\alpha$ send $1,\ldots,r$ increasingly
to the first $\alpha_i$ points in each $B_i$, and send the remaining
points increasingly to the complement. It is the minimal element
of its $P$--$J$ double coset.

Indeed, right multiplication by $J$ sorts the images of the two
parts separately, and left multiplication by $P$ brings the
selected points to the first $\alpha_i$ places in each block.
Inversions removed by these sorts are precisely the inversions
within the corresponding parts. The remaining inversions are
the cross-part, cross-block inversions of $d_\alpha$. Counting
these separately shows the standard additive decomposition
\[
 w=p\,d_\alpha\,j,\quad p\in P,\quad j\in J,\qquad
 \ell(w)=\ell(p)+\ell(d_\alpha)+\ell(j),\tag{9}
\]
with $p$ chosen minimal modulo
$K_\alpha=P\cap d_\alpha Jd_\alpha^{-1}$.
Equivalently the minimal right-$J$ representatives in this double
coset are precisely $u d_\alpha$, for the minimal representatives
$u$ of $P/K_\alpha$, with additive lengths. This is also the
ordered-matching construction for the block matrix
(8). There is no assumed monotonicity of the $k_i$.

[§4, pp. 4–5, Eq. (9) and surrounding text; §2, p. 4, for the Hecke bimodule interpretation](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: ParabolicDoubleCosetMatrices, ParabolicMinimalRepresentatives, HeckeStandardBasisMultiplication, ParabolicHeckeSubalgebra.

Existing repository dependencies: none.

Immediate external dependencies: HeckeLengthAdditiveProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/ParabolicLengthAdditiveDecomposition.lean), [compilation evidence](evidence/ParabolicLengthAdditiveDecomposition-compile.json).

## MackeyCollisionCancellation: Mackey collision cancellation

Main result; pending.

### Article

Lemma 4.1 (Mackey collision cancellation). If some $\alpha_i\ge2$, then
$eT_wa=0$ for every $w\in Pd_\alpha J$, and
$aT_ve=0$ for every $v\in Jd_\alpha^{-1}P$.

[§4, Lemma 4.1 (lem:collision), p. 5; Eq. (8), p. 3, and Eq. (9), p. 5, for the indexing and representatives](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: ParabolicLengthAdditiveDecomposition, CollisionSimpleIntertwining, ParabolicSymmetrizer, ParabolicAntisymmetrizer, BlockParameterUnits, HeckeInversionAntiAutomorphism.

Existing repository dependencies: none.

Immediate external dependencies: HeckeLengthAdditiveProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/MackeyCollisionCancellation.lean), [compilation evidence](evidence/MackeyCollisionCancellation-compile.json).

## CollisionSimpleIntertwining: Length-additive simple intertwining at a collision

Main result; pending.

### Article

Two consecutive selected entries in $B_i$ yield simple
transpositions $s\in P$ and $t\in\mathfrak S_r$ with
$s d_\alpha=d_\alpha t$, both length-additively.

[§4, p. 5, first paragraph of the proof of Lemma 4.1 (some α_i ≥ 2)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §4, p. 5, at the start of the proof of Lemma 4.1. The type uses the count margins of Eq. (8) and the increasing representative specified in §4. The zero-based Coxeter generators swap adjacent positions, and permutation multiplication acts right to left. The subgroup S fixes the complement of the first r positions pointwise, so it is the embedded symmetric group on those positions. Both length equalities use the native type-A Coxeter length. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s compiled results and accepts compilation and axiom evidence from any Lean kernel version. The proposition elaborated with the configured project imports on Lean 4.36.0-rc2. The supplied defect-report URL returned HTTP 404, so its contents and any correction to this endpoint could not be verified. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=5 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects).

```lean
theorem CollisionSimpleIntertwining : ∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if Fin.val x < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let S := TauCeti.fiberSubgroup (fun x : Fin m =>
      if Fin.val x < r then (Option.none : Option (Fin m)) else Option.some x)
    let cs := TauCeti.permCoxeterSystem m
    let length := CoxeterSystem.length cs
    ∀ (α : {α : Fin r → Nat // (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}),
      let selected := fun i : Fin r =>
        Finset.filter (fun x => Fin.val (blockCoordinates x).2 < Subtype.val α i) (B i)
      ∀ (d : W),
        (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) →
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected i ∧
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected i) →
        ∀ (i : Fin r), 2 ≤ Subtype.val α i →
          ∃ (u v : Fin (m - 1)),
            let x := TauCeti.BraidGroup.strand u
            let y := TauCeti.BraidGroup.strandSucc u
            let s := CoxeterSystem.simple cs u
            let t := CoxeterSystem.simple cs v
            x ∈ selected i ∧ y ∈ selected i ∧
            d (TauCeti.BraidGroup.strand v) = x ∧
            d (TauCeti.BraidGroup.strandSucc v) = y ∧
            s ∈ P ∧ t ∈ S ∧ s * d = d * t ∧
            length (s * d) = length s + length d ∧
            length (d * t) = length d + length t
```

Immediate internal dependencies: ParabolicDoubleCosetMatrices, TypeACoxeterPresentationAndLength.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CollisionSimpleIntertwining.json), [proof](FusedCentrality/CollisionSimpleIntertwining.lean), [compilation evidence](evidence/CollisionSimpleIntertwining-compile.json).

## HeckeInversionAntiAutomorphism: Hecke inversion anti-automorphism fixes e and a

Main result; pending.

### Article

The anti-automorphism $T_w\mapsto T_{w^{-1}}$ fixes $a$ and $e$,
and proves the other assertion.

[§4, p. 5, end of the proof of Lemma 4.1](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

Let $R$, $v_s$, $H$, $T_s$ be as in [[def-hh-universal-coxeter-hecke-parameters-and-presentation]], let $(S,m)$, $W$, $\ell$ be as in [[def-hh-coxeter-matrix-word-group-and-length]], and let $\{T_w:w\in W\}$ be the standard basis of $H$ ([[thm-hh-generic-coxeter-hecke-standard-basis]]).

1. **Reversal anti-involution.** There is a unique $R$-algebra anti-automorphism $\#:H\to H$ with $T_s^{\#}=T_s$ for all $s\in S$; it is an involution and satisfies $T_w^{\#}=T_{w^{-1}}$ for all $w\in W$.

[Statement, introductory hypotheses and part 1 (reversal anti-involution)](https://alphabetamath.cc/item/lem-hh-hecke-anti-involution-bar-and-normalization)

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, ParabolicSymmetrizer, ParabolicAntisymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: HeckeReversal, HeckeReversalOnBasis (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/HeckeInversionAntiAutomorphism.lean), [compilation evidence](evidence/HeckeInversionAntiAutomorphism-compile.json).

## UniqueCollisionFreeDoubleCoset: Unique collision-free double coset and its minimum length

Main result; pending.

### Article

Since $\sum_i\alpha_i=r$ and there are $r$ blocks, the only
collision-free vector is $\alpha=(1,\ldots,1)$. Its minimal
representative is $\gamma$ of (5).
Thus no permutation of length less than $\ell(\gamma)$ belongs
to the surviving double coset.

[§4, p. 5, between Lemmas 4.1 and 4.2; see Eq. (8), p. 3, and Eq. (5), p. 2](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: ParabolicDoubleCosetMatrices, ParabolicLengthAdditiveDecomposition.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/UniqueCollisionFreeDoubleCoset.lean), [compilation evidence](evidence/UniqueCollisionFreeDoubleCoset-compile.json).

## InverseReplacementAfterSandwich: Inverse replacement after the sandwich

Main result; pending.

### Article

Lemma 4.2 (Inverse replacement after the sandwich). One has
\[
 a\Gamma^{-1}e=aT_{\gamma^{-1}}e,
 \qquad X=eT_\gamma aT_{\gamma^{-1}}e.
\]

[§4, Lemma 4.2 (lem:inverse), p. 5; §1, p. 2, Eqs. (5)–(6) for the algebra inverse and positive lift](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: FusedAntisymmetrizerIdentification, InverseLiftLengthTriangularity, UniqueCollisionFreeDoubleCoset, MackeyCollisionCancellation.

Existing repository dependencies: none.

Immediate external dependencies: SpanLeOfGenerators (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/InverseReplacementAfterSandwich.lean), [compilation evidence](evidence/InverseReplacementAfterSandwich-compile.json).

## InverseLiftLengthTriangularity: Strict length bound for the difference of the inverse lifts

Main result; pending.

### Article

For a reduced expression of $\gamma$, expand
$T_s^{-1}=T_s-(q-q^{-1})$. The term taking $T_s$ from every
factor is $T_{\gamma^{-1}}$. Every other term initially has
fewer than $\ell(\gamma)$ factors. Multiplication rule
(2) expresses such a term as a linear combination
of $T_v$ with $\ell(v)<\ell(\gamma)$. Therefore
\[
 \Gamma^{-1}-T_{\gamma^{-1}}
 \in\operatorname{span}_R\{T_v:\ell(v)<\ell(\gamma)\}.
\]
Every such $v$ lies outside $J\gamma^{-1}P$, by its minimality.
Lemma~4.1 consequently kills it between $a$ and $e$.
If all $k_i=1$ then $\gamma=1$ and the identity is immediate.

[§4, p. 5, proof of Lemma 4.2](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: FusedAntisymmetrizerIdentification, HeckeStandardBasisMultiplication.

Existing repository dependencies: none.

Immediate external dependencies: HeckeGeneratorInverse, HeckeReducedWordLift, HeckeRightAscentMultiplication, HeckeRightDescentMultiplication (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/InverseLiftLengthTriangularity.lean), [compilation evidence](evidence/InverseLiftLengthTriangularity-compile.json).

## ExactParabolicCompression: Exact parabolic compression

Main result; pending.

### Article

Proposition 5.1 (Exact parabolic compression). With $Z$ as in (7),
\[
 eZe=\beta X,\qquad \beta=\prod_{i=1}^r[k_i]_{q^2}.\tag{10}
\]

[§5, Proposition 5.1 (prop:compression), Eq. (10), p. 6; Z in §2, Eq. (7), p. 3](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: CentralRelativeNorm, MackeyCollisionCancellation, UniqueCollisionFreeDoubleCoset, SurvivingNormSummand, ParabolicCurlPoincareIndex.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/ExactParabolicCompression.lean), [compilation evidence](evidence/ExactParabolicCompression-compile.json).

## SurvivingParabolicIntersection: Surviving parabolic intersection and its right-coset representatives

Main result; pending.

### Article

Lemma~4.1 annihilates every norm summand whose
right-$J$ representative is outside $P\gamma J$.
The intersection for the sole remaining matrix is
\[
 K=P\cap\gamma J\gamma^{-1}
   =\prod_i\mathfrak S(B_i\setminus\{b_i+1\}).
\]
Its minimal right-$J$ representatives are $d=u\gamma$, where
$u$ runs over the minimal representatives of $P/K$.

[§5, p. 6, proof of Proposition 5.1, intersection and representatives after Eq. (10)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: ParabolicDoubleCosetMatrices, ParabolicLengthAdditiveDecomposition, UniqueCollisionFreeDoubleCoset.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/SurvivingParabolicIntersection.lean), [compilation evidence](evidence/SurvivingParabolicIntersection-compile.json).

## SurvivingNormSummand: Evaluation of an individual surviving norm summand

Main result; pending.

### Article

Its minimal right-$J$ representatives are $d=u\gamma$, where
$u$ runs over the minimal representatives of $P/K$.
Using additive lengths, the two parabolic $e$-actions, and
Lemma~4.2, each summand becomes
\[
 eT_daT_{d^{-1}}e
 =eT_uT_\gamma aT_{\gamma^{-1}}T_{u^{-1}}e
 =q^{2\ell(u)}X.
\]

[§5, p. 6, proof of Proposition 5.1, display following the surviving intersection](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: SurvivingParabolicIntersection, InverseReplacementAfterSandwich, ParabolicSymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: HeckeLengthAdditiveProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/SurvivingNormSummand.lean), [compilation evidence](evidence/SurvivingNormSummand-compile.json).

## ParabolicCurlPoincareIndex: Weighted transversal count and closed parabolic curl index

Main result; pending.

### Article

Within a block of size $k_i$, a representative of
$\mathfrak S_{k_i}/\mathfrak S_{k_i-1}$ is determined by the image of its first
point. Moving it $j$ places to the right creates exactly $j$
inversions, for $0\le j<k_i$. The disjoint blocks contribute
independently. Thus
\[
 \sum_{u\in P/K}q^{2\ell(u)}
 =\prod_i\sum_{j=0}^{k_i-1}q^{2j}=\beta,
\]
which proves (10).
\end{proof}

In Xiao's language, the common region of the surviving component
has been refined from $P$ to $K$, and the closed parabolic curl
has value $[P:K]=\prod_i k_i$ at $q=1$.
Its Hecke value is precisely the Poincar\'e index $\beta$ computed
above. This evaluation, rather than an assumed isotopy, is the
new $q$-deformed curl rule used here.

[§5, p. 6, last display of the proof of Proposition 5.1 and the following paragraph](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: SurvivingParabolicIntersection, TypeACoxeterPresentationAndLength.

Existing repository dependencies: none.

Immediate external dependencies: FiniteProductOfSums (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/ParabolicCurlPoincareIndex.lean), [compilation evidence](evidence/ParabolicCurlPoincareIndex-compile.json).

## EvaluatedStackedMapCommutation: Stacked-map commutation on the regular induction strand

Main result; pending.

### Article

We use the conventions of Xiao [3, \S\S1.2,2,3.1,7]:
regions carry the acting groups, an upward strand
$\mathsf I^{G,H}_{\bar\alpha}$ denotes an induction bimodule, a downward
strand denotes restriction, horizontal juxtaposition balances over
the middle algebra, and vertical stacking is read bottom to top.
All displayed diagram identities mean equality of evaluated maps,
not equality of raw planar shapes.

Lemma~3.1 says that $Z$ is central in $\mathcal H_m$.
For any $y\in e\mathcal H_m e$, one has $ey=ye=y$, and therefore
\[
 (eZe)y=eZy=e yZ=y(eZe).
\]
Since $\beta$ is a unit, Proposition~5.1 gives
$X=\beta^{-1}eZe$, which is central in the corner.

The final equality of stacked maps can be displayed on the
regular induction strand, with $R_x$ denoting right multiplication
by the explicitly constructed element $x$:
\[
 \stacked{R_X}{R_y}
 \ =\ \beta^{-1}\stacked{R_{eZe}}{R_y}
 \ =\ \beta^{-1}\stacked{R_y}{R_{eZe}}
 \ =\ \stacked{R_y}{R_X}.
\]
The middle equality is exactly the preceding algebra calculation.
Every coupon is expanded by its earlier definition. The displayed
commutation is thus a proved equality of evaluated diagrams.

[§5, p. 6, proof of Theorem 1.1 and the subsequent equality of evaluated stacked maps (regular 𝓗_m–R boundary)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: FullCentrality, TypedHeckeCurlEvaluation, ExactParabolicCompression, BlockParameterUnits.

Existing repository dependencies: none.

Immediate external dependencies: RightMultiplicationLinearMap (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/EvaluatedStackedMapCommutation.lean), [compilation evidence](evidence/EvaluatedStackedMapCommutation-compile.json).

## ClassicalCentralSubsetSum: Central sum of classical subset antisymmetrizers

Main result; pending.

### Article

For clarity we give the shorter group-algebra argument in the
original, undeformed diagram language.
For every $r$-element subset $S\subseteq\{1,\ldots,m\}$ define
$A_S=\sum_{w\in\mathfrak S(S)}\operatorname{sgn}(w)w$ and
$C_r=\sum_{|S|=r}A_S$. These are finite scoped sums of
admissible regular-strand dots. Conjugation sends $A_S$ to
$A_{gS}$; hence $C_r$ is central in $\mathbb C[W]$.

[§6, p. 7, definitions of A_S and C_r and centrality in ℂ[W]](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: RegularInductionDotEvaluation.

Existing repository dependencies: none.

Immediate external dependencies: PermutationSignProduct, GroupAlgebraBasisProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/ClassicalCentralSubsetSum.lean), [compilation evidence](evidence/ClassicalCentralSubsetSum-compile.json).

## ClassicalSubsetSandwich: Classical collision cancellation and transversal sandwich

Main result; pending.

### Article

For every $r$-element subset $S\subseteq\{1,\ldots,m\}$ define
$A_S=\sum_{w\in\mathfrak S(S)}\operatorname{sgn}(w)w$ and
$C_r=\sum_{|S|=r}A_S$. These are finite scoped sums of
admissible regular-strand dots. Conjugation sends $A_S$ to
$A_{gS}$; hence $C_r$ is central in $\mathbb C[W]$.
If $S$ contains two points of a $P$-block, their transposition
is simultaneously trivial under $e$ and negative under $A_S$,
so $eA_Se=0$. All remaining subsets are block transversals.
The $P$-action is transitive on them; since $ep=pe=e$, their
compressed diagrams all equal $X$ at $q=1$.

[§6, p. 7, paragraph before the classical compression display](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: ClassicalCentralSubsetSum, FusedAntisymmetrizerIdentification, ParabolicSymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: PermutationSignSwap, GroupAlgebraBasisProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/ClassicalSubsetSandwich.lean), [compilation evidence](evidence/ClassicalSubsetSandwich-compile.json).

## ClassicalParabolicCompression: Classical parabolic compression

Main result; pending.

### Article

For every $r$-element subset $S\subseteq\{1,\ldots,m\}$ define
$A_S=\sum_{w\in\mathfrak S(S)}\operatorname{sgn}(w)w$ and
$C_r=\sum_{|S|=r}A_S$.

[…]

The $P$-action is transitive on them; since $ep=pe=e$, their
compressed diagrams all equal $X$ at $q=1$.
There are $\prod_i k_i$ transversals, giving
\[
 eC_re=\left(\prod_i k_i\right)X.
\]
This is the group version of (10), with the
same Mackey intersection and the ordinary finite curl index.

[§6, p. 7, classical compression display and following paragraph](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: ClassicalSubsetSandwich, ParabolicCurlPoincareIndex.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FusedCentrality/ClassicalParabolicCompression.lean), [compilation evidence](evidence/ClassicalParabolicCompression-compile.json).

## OneDimensionalIdealNormalization: One-dimensional ideal generator normalization correction

Main result; pending.

### Article

There is a harmless normalization wording error in
[1, proof of Proposition 9.5(1)]: a nonzero generator of a
one-dimensional ideal is a nonzero scalar multiple of a minimal
central idempotent; it need not itself be idempotent.
For example $1-s\in\mathbb C[\mathfrak S_2]$ satisfies $(1-s)^2=2(1-s)$.
The source's centrality conclusion is unaffected.

[§7, p. 7, wording correction to the proof of [1, Proposition 9.5(1)] and example](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-centrality.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The owner designates the new English manuscript as the original article. Its local TeX and matching PDF agree in §7, p. 7 on the normalization correction and the complex group-algebra example. The semisimple-algebra setting comes from arXiv:2001.11372v1, proof of Proposition 9.5(1), which the manuscript cites for the wording correction. The supplied defect-report URL returned HTTP 404, and the plan provides no portal source for this endpoint. [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects).

```lean
theorem OneDimensionalIdealNormalization : (∀ (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A] [IsSemisimpleRing A]
    (I : Ideal A) [Ideal.IsTwoSided I], Module.finrank K (↥I) = 1 →
    ∀ x : A, x ≠ 0 → Ideal.span ({x} : Set A) = I →
      x ∈ Subring.center A ∧
        ∃ (e : A) (c : K), e ≠ 0 ∧ IsIdempotentElem e ∧ e ∈ Subring.center A ∧
          (∀ f : A, IsIdempotentElem f → f ∈ Subring.center A → f * e = f → f = 0 ∨ f = e) ∧
          c ≠ 0 ∧ x = c • e) ∧
  (let x : MonoidAlgebra Complex (Equiv.Perm (Fin 2)) :=
    1 - MonoidAlgebra.single (Equiv.swap (0 : Fin 2) (1 : Fin 2)) 1
   let I := Ideal.span ({x} : Set (MonoidAlgebra Complex (Equiv.Perm (Fin 2))))
   Ideal.IsTwoSided I ∧ Module.finrank Complex (↥I) = 1 ∧
     x ≠ 0 ∧ x ^ 2 = (2 : Complex) • x ∧ ¬ IsIdempotentElem x)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: SemisimpleIdealIdempotent, GroupAlgebraBasisProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/OneDimensionalIdealNormalization.json), [proof](FusedCentrality/OneDimensionalIdealNormalization.lean), [compilation evidence](evidence/OneDimensionalIdealNormalization-compile.json).

## TypeACoxeterPresentationAndLength: Type-A Coxeter presentation and inversion length

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

4. **Type A.** Let $n\ge2$, $S=\{s_1,\dots,s_{n-1}\}$ and $m(s_i,s_j):=3$ if $|i-j|=1$, $m(s_i,s_j):=2$ if $|i-j|>1$ (a Coxeter matrix of type $A_{n-1}$). Then $s_i\mapsto(i\ i+1)$ extends to an isomorphism $W\to S_n$ (the letters $1,\dots,n$ carry the library's symmetric group by the order-preserving identification with $\{0,\dots,n-1\}$, under which $(i\ i+1)$ is the adjacent transposition $(i-1\ i)$), and for every $w\in W$,
$$\ell(w)=\operatorname{inv}\bigl(\varphi(w)\bigr),$$
the inversion number of the corresponding permutation ([[def-inversions-inversion-number-and-sign]]). In particular a word in the $s_i$ is reduced if and only if its length equals the inversion number of its value.

[Statement, part 4 (Type A)](https://alphabetamath.cc/item/thm-hh-parabolic-minimal-representatives-and-length-additivity)

### Lean statement

Translation source: portal. Alphabeta Math item thm-hh-parabolic-minimal-representatives-and-length-additivity, Statement, part 4 (Type A), supplies the endpoint because item.article is null. CoxeterMatrix.A encodes the stated matrix, and the swap on Fin n exchanges the zero-based indices i and i+1, corresponding to the one-based letters i+1 and i+2. The new manuscript’s TeX and matching PDF give context in §1. The supplied defect-report URL returned HTTP 404, so its contents could not be reviewed. The post-Step 2 owner clarification in input.request authorizes reuse of the owner’s Lean proofs and accepts kernel versions with compilation and axiom evidence. A local check on the pinned Lean 4.36.0-rc2 used TauCeti’s permutation Coxeter system and inversion-length theorem and reported the axioms propext, Classical.choice, and Quot.sound. https://alphabetamath.cc/item/thm-hh-parabolic-minimal-representatives-and-length-additivity https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects).

```lean
theorem TypeACoxeterPresentationAndLength : ∀ (n : Nat), 2 ≤ n →
  let M := CoxeterMatrix.A (n - 1)
  let cs := CoxeterMatrix.toCoxeterSystem M
  let invCount := fun σ : Equiv.Perm (Fin n) =>
    Finset.card (Finset.filter
      (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1) Finset.univ)
  ∃ φ : CoxeterMatrix.Group M ≃* Equiv.Perm (Fin n),
    (∀ i : Fin (n - 1),
      φ (CoxeterSystem.simple cs i) =
        Equiv.swap (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)) ∧
    (∀ w : CoxeterMatrix.Group M, CoxeterSystem.length cs w = invCount (φ w)) ∧
    (∀ word : List (Fin (n - 1)), CoxeterSystem.IsReduced cs word ↔
      List.length word = invCount (φ (CoxeterSystem.wordProd cs word)))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: CoxeterSystemOfExchange, CoxeterSystemOfExchangeSimple (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TypeACoxeterPresentationAndLength.json), [proof](FusedCentrality/TypeACoxeterPresentationAndLength.lean), [compilation evidence](evidence/TypeACoxeterPresentationAndLength-compile.json).

## ParabolicMinimalRepresentatives: Unique one-sided parabolic coset minima and length additivity

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

Let $(W,S)$ be a Coxeter system with finite $S$, presented by a Coxeter matrix, and let $\ell$ be word length in $S$. Let $\rho$ be its canonical real reflection representation on $V=\mathbb R^S$, with basis $(e_s)_{s\in S}$, root system $\Phi=\{\rho(w)e_s:w\in W,s\in S\}$ and positive roots $\Phi_+$, the roots with nonnegative basis coordinates. For $I,K\subseteq S$, write $W_I=\langle I\rangle$, $V_I=\operatorname{span}\{e_i:i\in I\}$, $\Phi_I=\{\rho(u)e_i:u\in W_I,i\in I\}$ and $\Phi_I^+=\Phi_I\cap\Phi_+$.

Every set $xW_I=\{xu:u\in W_I\}$ has a unique element $d$ of minimum length, and $x=du$ with $u\in W_I$ and $\ell(x)=\ell(d)+\ell(u)$.

[Statement, Coxeter setup and minimum and factorization clause for xW_I](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-prop-parabolic-minimum-interface-artin-tits-prerequisites)

### Lean statement

Translation source: portal. The selected endpoint has no manuscript statement. The source is the Coxeter setup and the minimum and length-additive factorization clause for xW_I in the Alphabeta Math item “Parabolic root subsystems and unique coset minima”. The local root-space definitions use finitely supported real coordinates, which are all real coordinates for finite S. The post-Step2 owner clarification in input.request and OWNER-DIRECTION.md authorizes reuse of the owner’s Lean proofs and accepts any kernel version with compilation and axiom evidence. The type elaborated on the native Lean 4.36.0-rc2 pin, where the registered TauCeti right-factor declarations had standard axiom dependencies. The supplied defect-report URL returned HTTP 404, so its contents could not be reviewed. https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-prop-parabolic-minimum-interface-artin-tits-prerequisites https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects).

```lean
theorem ParabolicMinimalRepresentatives : ∀ {S W : Type*} [Finite S] [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W),
  let length := CoxeterSystem.length cs
  let V := Finsupp S Real
  let rho := CoxeterSystem.geometricRepresentation cs
  let e : S → V := fun s => Finsupp.single s 1
  let roots : Set V := {a | ∃ (w : W) (s : S), rho w (e s) = a}
  let positiveRoots : Set V := {a | a ∈ roots ∧ ∀ s : S, 0 ≤ a s}
  let parabolic := CoxeterSystem.parabolic cs
  let _parabolicSpace : Set S → Submodule Real V :=
    fun J => Submodule.span Real (e '' J)
  let parabolicRoots : Set S → Set V :=
    fun J => {a | ∃ (u : W) (i : S), u ∈ parabolic J ∧ i ∈ J ∧ rho u (e i) = a}
  let _positiveParabolicRoots : Set S → Set V :=
    fun J => parabolicRoots J ∩ positiveRoots
  ∀ (I : Set S) (x : W),
    let coset : Set W := {y | ∃ u : W, u ∈ parabolic I ∧ y = x * u}
    let isMinimum : W → Prop :=
      fun d => d ∈ coset ∧ ∀ y : W, y ∈ coset → length d ≤ length y
    ∃ d : W, isMinimum d ∧
      (∀ y : W, isMinimum y → y = d) ∧
      ∃ u : W, u ∈ parabolic I ∧ x = d * u ∧ length x = length d + length u
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MinimalRightFactor, MinimalLeftFactor, MinimalRightFactorLength, MinimalLeftFactorLength (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicMinimalRepresentatives.json), [proof](FusedCentrality/ParabolicMinimalRepresentatives.lean), [compilation evidence](evidence/ParabolicMinimalRepresentatives-compile.json).

## ParabolicHeckeSubalgebra: Parabolic Hecke subalgebras, induction, and restriction

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

Let $(S,m)$ be a finite Coxeter matrix, $W$ its presented group with length $\ell$ and standard parabolic subgroup $W_J=\langle J\rangle$ for $J\subseteq S$ ([[def-hh-coxeter-matrix-word-group-and-length]]). Let $R$, $H$, and the standard basis $\{T_w:w\in W\}$ be those of [[def-hh-universal-coxeter-hecke-parameters-and-presentation]] and [[thm-hh-generic-coxeter-hecke-standard-basis]]. Use the inherited parameters $v_j$ on the restricted Coxeter system $W_J$; distinct odd-edge components of $J$ may therefore carry the same parameter when they lie in one odd-edge component of $S$.

**Parabolic Hecke subalgebra.** Define the candidate $R$-submodule
$$
H_J:=\bigoplus_{u\in W_J}R T_u\subseteq H.
$$
The justifying theorem [[thm-hh-parabolic-hecke-freeness-and-induced-bases]] proves it is a subalgebra, is generated by $T_j$ for $j\in J$, and is the embedded image of the restricted-system Hecke algebra over $R$. The same theorem proves the left and right freeness assertions needed by the induced-module construction below.

For a left $H_J$-module $M$, define its **parabolic induction** to be the balanced tensor product
$$
\operatorname{Ind}_{J}^{W}(M):=H\otimes_{H_J}M,
$$
formed from the right $H_J$-module $H$ and left $H_J$-module $M$ ([[def-tensor-product-of-modules-by-generators-and-relations]], [[thm-universal-property-of-module-tensor-products]]). Thus $(h k)\otimes m=h\otimes(km)$ for $h\in H$, $k\in H_J$, and $m\in M$. The left $H$-action is $a\cdot(h\otimes m)=(ah)\otimes m$; it respects balancing because $(ahk)\otimes m=(ah)\otimes(km)$, and its module laws follow from associativity and the unit of $H$.

For a left $H$-module $N$, define **parabolic restriction** $\operatorname{Res}_{J}^{W}(N)$ to be its underlying $R$-module with the $H_J$-action obtained from the inclusion $H_J\hookrightarrow H$ proved by the same justifier. These constructions use left modules throughout; the theorem below also records the opposite right-module decomposition of $H$ so the two coset conventions remain explicit.

[Definition](https://alphabetamath.cc/item/def-hh-parabolic-hecke-subalgebra-and-induced-module)

### Lean statement

Translation source: portal. The plan selects the Definition in Alphabeta Math item def-hh-parabolic-hecke-subalgebra-and-induced-module. The translation uses the ambient odd-edge classes for both presentations over the same Laurent coefficient ring, with the portal's right cosets W_J d and left cosets d W_J. Its fields identify the constructed image with the span of the parabolic standard basis and give both finitely supported coordinate expansions. Induction uses the actual balanced quotient with left H-action, and restriction pulls the action back along the inclusion on the original module. The structural proof obligation explicitly takes the endpoint's Finite S instance and requires no finiteness of W. Lean 4.36.0-rc2 elaborated the type and value with the named proof obligations as parameters. The proofs of those obligations remain for Step 4, including the generic unequal-parameter basis and freeness obligations. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md authorizes reuse of the owner's Lean proofs and accepts kernel versions with compilation and axiom evidence. The exact owner tensor connection is recorded under the BalancedTensorUniversalProperty request ID. The supplied defect-report URL returned HTTP 404, so its contents could not be assessed. https://alphabetamath.cc/item/def-hh-parabolic-hecke-subalgebra-and-induced-module https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects).

```lean
def ParabolicHeckeSubalgebra : ∀ (S : Type _) [Finite S] (matrix : CoxeterMatrix S) (J : Set S),
  let oddClasses := Relation.EqvGen.setoid
    (fun i j : S => i ≠ j ∧ Odd (CoxeterMatrix.M matrix i j))
  let components := Quotient oddClasses
  let R := AddMonoidAlgebra Int (Finsupp components Int)
  let exponent := fun i : S => Finsupp.single (Quotient.mk oddClasses i) (1 : Int)
  let v := fun i : S => (AddMonoidAlgebra.single (exponent i) (1 : Int) : R)
  let vInv := fun i : S => (AddMonoidAlgebra.single (-exponent i) (1 : Int) : R)
  let relations := fun (U : Type _) (matrixU : CoxeterMatrix U) (index : U → S)
      (x y : FreeAlgebra R U) =>
    (∃ i : U,
      x = (FreeAlgebra.ι R i - algebraMap R (FreeAlgebra R U) (v (index i))) *
        (FreeAlgebra.ι R i + algebraMap R (FreeAlgebra R U) (vInv (index i))) ∧ y = 0) ∨
    (∃ i j : U, i ≠ j ∧ CoxeterMatrix.M matrixU i j ≠ 0 ∧
      x = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU i j)) ∧
      y = List.prod (List.map (FreeAlgebra.ι R) (CoxeterSystem.braidWord matrixU j i)))
  let rel := relations S matrix (id : S → S)
  let H := RingQuot rel
  let T : S → H := fun i => RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i)
  let W := CoxeterMatrix.Group matrix
  let cs := CoxeterMatrix.toCoxeterSystem matrix
  let WJ := CoxeterSystem.parabolic cs J
  let Tw : W → H := fun w =>
    List.prod (List.map T (Classical.choose (CoxeterSystem.exists_isReduced cs w)))
  let JType := {j : S // j ∈ J}
  let matrixJ : CoxeterMatrix JType :=
    { M := Matrix.of (fun i j : JType => CoxeterMatrix.M matrix i.val j.val)
      isSymm := Matrix.IsSymm.submatrix (CoxeterMatrix.isSymm matrix) Subtype.val
      diagonal := fun i => CoxeterMatrix.diagonal matrix i.val
      off_diagonal := fun i j h =>
        CoxeterMatrix.off_diagonal matrix i.val j.val (fun e => h (Subtype.ext e)) }
  let relJ : FreeAlgebra R JType → FreeAlgebra R JType → Prop :=
    relations JType matrixJ (fun j : JType => j.val)
  let Hrestricted := RingQuot relJ
  let Trestricted : JType → Hrestricted := fun j =>
    RingQuot.mkAlgHom R relJ (FreeAlgebra.ι R j)
  let generators : Set H := Set.range (fun j : JType => T j.val)
  let parabolicBasisVectors : Set H := Set.range (fun u : WJ => Tw u.val)
  let DR := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (CoxeterSystem.simple cs j.val * d)}
  let DL := {d : W // ∀ j : JType,
    CoxeterSystem.length cs d < CoxeterSystem.length cs (d * CoxeterSystem.simple cs j.val)}
  Σ Hj : Subalgebra R H, Σ embedding : Hrestricted →ₐ[R] H,
    PProd
    (
      (∀ j : JType, embedding (Trestricted j) = T j.val) ∧
      Function.Injective embedding ∧
      AlgHom.range embedding = Hj ∧
      Hj = Algebra.adjoin R generators ∧
      Subalgebra.toSubmodule Hj = Submodule.span R parabolicBasisVectors ∧
      (∃ basis : Module.Basis W R H, ∀ w : W, basis w = Tw w) ∧
      (∀ word : List S, CoxeterSystem.IsReduced cs word →
        Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
      (∃ basis : Module.Basis WJ R Hj, ∀ u : WJ, (basis u).val = Tw u.val) ∧
      (∀ x : H, ∃! coefficients : Finsupp DR Hj,
        Finsupp.sum coefficients (fun d k => k.val * Tw d.val) = x) ∧
      (∀ x : H, ∃! coefficients : Finsupp DL Hj,
        Finsupp.sum coefficients (fun d k => Tw d.val * k.val) = x)
    )
    ((∀ (M : Type _) [AddCommGroup M] [Module Hj M],
        Σ I : Type _, Σ addI : AddCommGroup I,
          letI : AddCommGroup I := addI
          Σ actI : Module H I,
            letI : Module H I := actI
            { pure : H → M → I //
              (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
              (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
              (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
              (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
              (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
                (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
                (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
                (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
                ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m) }) ×
     (∀ (N : Type _) [AddCommGroup N] [Module H N],
        letI : Module R N := Module.compHom N (algebraMap R H)
        Σ actN : Module Hj N,
          letI : Module Hj N := actN
          PLift ((∀ (k : Hj) (n : N), k • n = k.val • n) ∧
            (∀ (r : R) (n : N), (algebraMap R Hj r) • n = r • n)))) := by
  intro S finiteS matrix J oddClasses components R exponent v vInv relations rel H T W cs WJ Tw
    JType matrixJ relJ Hrestricted Trestricted generators parabolicBasisVectors DR DL
  classical
  let induction : ∀ {R H : Type _} [CommRing R] [Ring H] [Algebra R H]
      (Hj : Subalgebra R H),
      ∀ (M : Type _) [AddCommGroup M] [Module Hj M],
        Σ I : Type _, Σ addI : AddCommGroup I,
          letI : AddCommGroup I := addI
          Σ actI : Module H I,
            letI : Module H I := actI
            { pure : H → M → I //
              (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
              (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
              (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
              (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
              (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
                (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
                (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
                (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
                ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m) } := by
    intro R H ringR ringH alg Hj M addM modM
    let F := Finsupp M H
    let single : M → H → F := fun m h => Finsupp.single m h
    let relationsM : Set F := {x |
      (∃ m m' : M, x = single (m + m') 1 - (single m 1 + single m' 1)) ∨
      (∃ (k : Hj) (m : M), x = single m k.val - single (k • m) 1)}
    let K : Submodule H F := Submodule.span H relationsM
    let I := HasQuotient.Quotient F K
    let pure : H → M → I := fun h m => Submodule.mkQ K (single m h)
    refine ⟨I, inferInstance, inferInstance, pure, ?_⟩
    exact show (
      (∀ (h h' : H) (m : M), pure (h + h') m = pure h m + pure h' m) ∧
      (∀ (h : H) (m m' : M), pure h (m + m') = pure h m + pure h m') ∧
      (∀ (h : H) (k : Hj) (m : M), pure (h * k.val) m = pure h (k • m)) ∧
      (∀ (a h : H) (m : M), a • pure h m = pure (a * h) m) ∧
      (∀ (A : Type _) [AddCommGroup A] (b : H → M → A),
        (∀ (h h' : H) (m : M), b (h + h') m = b h m + b h' m) →
        (∀ (h : H) (m m' : M), b h (m + m') = b h m + b h m') →
        (∀ (h : H) (k : Hj) (m : M), b (h * k.val) m = b h (k • m)) →
        ∃! lift : AddMonoidHom I A, ∀ (h : H) (m : M), lift (pure h m) = b h m)
    ) from parabolicHecke_balancedInduction Hj M
  let restriction : ∀ {R H : Type _} [CommRing R] [Ring H] [Algebra R H]
      (Hj : Subalgebra R H),
      ∀ (N : Type _) [AddCommGroup N] [Module H N],
        letI : Module R N := Module.compHom N (algebraMap R H)
        Σ actN : Module Hj N,
          letI : Module Hj N := actN
          PLift ((∀ (k : Hj) (n : N), k • n = k.val • n) ∧
            (∀ (r : R) (n : N), (algebraMap R Hj r) • n = r • n)) := by
    intro R H ringR ringH alg Hj N addN modN
    letI : Module Hj N := Module.compHom N (AlgHom.toRingHom (Subalgebra.val Hj))
    exact ⟨inferInstance, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  let onFree : FreeAlgebra R JType →ₐ[R] H :=
    FreeAlgebra.lift R (fun j : JType => T j.val)
  let respects : ∀ x y : FreeAlgebra R JType, relJ x y → onFree x = onFree y :=
    show ∀ x y : FreeAlgebra R JType, relJ x y → onFree x = onFree y from
      parabolicHecke_respectsRelations S matrix J
  let embedding : Hrestricted →ₐ[R] H :=
    RingQuot.liftAlgHom R ⟨onFree, fun {x y} h => respects x y h⟩
  let mapGenerators : ∀ j : JType, embedding (Trestricted j) = T j.val := by
    intro j
    calc
      embedding (Trestricted j) = onFree (FreeAlgebra.ι R j) :=
        RingQuot.liftAlgHom_mkAlgHom_apply R onFree (fun {x y} h => respects x y h)
          (FreeAlgebra.ι R j)
      _ = T j.val := FreeAlgebra.lift_ι_apply (fun k : JType => T k.val) j
  let Hj := AlgHom.range embedding
  let structureProof := show (
      (∀ j : JType, embedding (Trestricted j) = T j.val) ∧
      Function.Injective embedding ∧
      AlgHom.range embedding = Hj ∧
      Hj = Algebra.adjoin R generators ∧
      Subalgebra.toSubmodule Hj = Submodule.span R parabolicBasisVectors ∧
      (∃ basis : Module.Basis W R H, ∀ w : W, basis w = Tw w) ∧
      (∀ word : List S, CoxeterSystem.IsReduced cs word →
        Tw (CoxeterSystem.wordProd cs word) = List.prod (List.map T word)) ∧
      (∃ basis : Module.Basis WJ R Hj, ∀ u : WJ, (basis u).val = Tw u.val) ∧
      (∀ x : H, ∃! coefficients : Finsupp DR Hj,
        Finsupp.sum coefficients (fun d k => k.val * Tw d.val) = x) ∧
      (∀ x : H, ∃! coefficients : Finsupp DL Hj,
        Finsupp.sum coefficients (fun d k => Tw d.val * k.val) = x)
    ) from @parabolicHecke_structure S finiteS matrix J embedding mapGenerators
  refine ⟨Hj, embedding, PProd.mk ?_ (Prod.mk ?_ ?_)⟩
  · exact structureProof
  · exact induction (R := R) (H := H) Hj
  · exact restriction (R := R) (H := H) Hj
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, BalancedTensorUniversalProperty.

Existing repository dependencies: none.

Immediate external dependencies: CoxeterHeckeLift, ParabolicGroupHomRange, ParabolicGroupHomInjective, ParabolicGroupHomLength, HeckeBasisValues, ParabolicReducedWords (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicHeckeSubalgebra.json), [proof](FusedCentrality/ParabolicHeckeSubalgebra.lean), [compilation evidence](evidence/ParabolicHeckeSubalgebra-compile.json).

## BalancedTensorUniversalProperty: Universal property of the tensor product for balanced maps into abelian groups

Prerequisite; pending.

### Article

No original article statement.

### Alphabeta Math

Let $R$ be a unital ring, $M$ a right $R$-module, $N$ a left $R$-module, and

$$\tau:M\times N\longrightarrow M\otimes_RN,\qquad \tau(m,n)=m\otimes n.$$

The map $\tau$ is balanced ([[def-balanced-and-bilinear-maps]]). For every abelian group $A$ and every balanced map $b:M\times N\to A$, there is a unique group homomorphism

$$\overline b:M\otimes_RN\longrightarrow A$$

such that $\overline b(m\otimes n)=b(m,n)$ for all $m,n$. Consequently composition with $\tau$ is a bijection

$$\operatorname{Hom}_{\mathbf{Ab}}(M\otimes_RN,A)\cong\operatorname{Bal}_R(M,N;A).$$

[Statement](https://alphabetamath.cc/item/thm-universal-property-of-module-tensor-products)

### Lean statement

Translation source: portal. The plan selects the Statement of Alphabeta Math’s “Universal property of the tensor product for balanced maps into abelian groups” (thm-universal-property-of-module-tensor-products) as this prerequisite. The type uses the portal’s additive quotient by the two additivity relations and the scalar balance relation, with a right action encoded as a module over MulOpposite R. Under the post-Step2 owner clarification in input.request and OWNER-DIRECTION.md, the statement reuses Ian Xiao’s ModuleTensorUniversalProperty from mackey-bimodule-diagrams-lean. The owner’s unchanged proof body compiled for this type on the native Lean 4.36.0-rc2 pins and the axiom check reported propext, Classical.choice, and Quot.sound. The supplied defect-report URL returned HTTP 404, so its contents could not be reviewed. https://alphabetamath.cc/item/thm-universal-property-of-module-tensor-products https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects).

```lean
theorem BalancedTensorUniversalProperty : ∀ (R : Type*) (M : Type*) (N : Type*) [Ring R]
  [AddCommGroup M] [AddCommGroup N] [Module (MulOpposite R) M] [Module R N],
  let F := Finsupp (Prod M N) Int
  let gen : Prod M N → F := fun p => Finsupp.single p 1
  let H : AddSubgroup F := AddSubgroup.closure
    { x | (∃ (m m' : M) (n : N),
        x = gen (m + m', n) - gen (m, n) - gen (m', n)) ∨
      (∃ (m : M) (n n' : N),
        x = gen (m, n + n') - gen (m, n) - gen (m, n')) ∨
      (∃ (r : R) (m : M) (n : N),
        x = gen (MulOpposite.op r • m, n) - gen (m, r • n)) }
  let T := HasQuotient.Quotient F H
  let τ : Prod M N → T := fun p => QuotientAddGroup.mk' H (gen p)
  ((∀ (m m' : M) (n : N), τ (m + m', n) = τ (m, n) + τ (m', n)) ∧
    (∀ (m : M) (n n' : N), τ (m, n + n') = τ (m, n) + τ (m, n')) ∧
    (∀ (r : R) (m : M) (n : N), τ (MulOpposite.op r • m, n) = τ (m, r • n))) ∧
  (∀ (A : Type*) [AddCommGroup A],
    let Bal := { b : Prod M N → A //
      (∀ (m m' : M) (n : N), b (m + m', n) = b (m, n) + b (m', n)) ∧
      (∀ (m : M) (n n' : N), b (m, n + n') = b (m, n) + b (m, n')) ∧
      (∀ (r : R) (m : M) (n : N), b (MulOpposite.op r • m, n) = b (m, r • n)) }
    (∀ b : Bal, ∃! lift : AddMonoidHom T A, ∀ m n, lift (τ (m, n)) = b.val (m, n)) ∧
    (∃ e : Equiv (AddMonoidHom T A) Bal, ∀ f p, (e f).val p = f (τ p)))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: AdditiveTensorLift, QuotientLinearLift, SpanLeOfGenerators (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BalancedTensorUniversalProperty.json), [proof](FusedCentrality/BalancedTensorUniversalProperty.lean), [compilation evidence](evidence/BalancedTensorUniversalProperty-compile.json).
