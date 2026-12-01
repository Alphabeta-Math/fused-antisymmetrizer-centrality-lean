# Project

The current complete paper is the [kernel-generation and centrality PDF](english/fused-antisymmetrizer-kernel-and-centrality.pdf).
Historical centrality endpoint citations below are pinned to the exact earlier
manuscript in Git history, preserving their original page and equation locators.

## FullCentrality: Full centrality

Main result; compiled and axiom-checked.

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

[§1, pp. 1–2 (setup and Eqs. (1)–(6)); Theorem 1.1 (thm:centrality), p. 2; §7, p. 7 (scope)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The owner-designated local TeX and matching PDF agree on Theorem 1.1, §1, pp. 1–2, Eqs. (1)–(6), with the scope stated in §7. The type quantifies over commutative unital rings, unit q, and exactly N + 1 ≥ 2 arbitrary positive block sizes with unit Q_P. It uses the native type-A Hecke presentation, right-to-left permutation composition, Coxeter inversion length and the consecutive-block stabilizer in zero-based coordinates. The descending factors in Eq. (5) give the positive lift, and Eq. (6) takes its inverse in the unit group of the Hecke algebra. The conclusion places X in the center of Mathlib’s idempotent corner. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of verified owner proofs and accepts kernel versions with retained compilation evidence. It leaves Theorem 1.1 as stated in the manuscript. The endpoint type elaborated in the shared slot on Lean 4.36.0-rc2. The public PDF URL returned HTTP 503, so the local TeX and PDF were used. The defect-report URL returned HTTP 404, and issue searches by theorem title, number, and internal ID returned no matches. Any correction in the inaccessible report remains unverified. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem FullCentrality : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units H := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
      ∃ (he : IsIdempotentElem e) (x : IsIdempotentElem.Corner he),
        (Subtype.val x : H) = X ∧ x ∈ Set.center (IsIdempotentElem.Corner he)
```

Immediate internal dependencies: CentralRelativeNorm, ParabolicAntisymmetrizer, ExactParabolicCompression, BlockParameterUnits, ParabolicSymmetrizer, FusedAntisymmetrizerIdentification.

Existing repository dependencies: none.

Immediate external dependencies: CornerMembership, MathlibNativeCornerMembership, MathlibNativeIdempotentCorner (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FullCentrality.json), [proof](FusedCentrality/FullCentrality.lean), [compilation evidence](evidence/FullCentrality-compile.json).

## HeckeStandardBasisMultiplication: Hecke standard basis and multiplication

Main result; compiled and axiom-checked.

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

[§1, p. 1, Eqs. (1)–(2)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=1)

### Alphabeta Math

Let $(S,m)$, $W$, $\ell$ be as in [[def-hh-coxeter-matrix-word-group-and-length]]; let $R$, $v_s$, $H$, $T_s$ be as in [[def-hh-universal-coxeter-hecke-parameters-and-presentation]]; let $T_w$ for $w\in W$ and the spanning statement be as in [[lem-hh-reduced-word-independence-and-length-multiplication]]; and let $E$, $P_s$, $Q_s$ and $P_w$ be as in [[lem-hh-commuting-left-right-hecke-length-operators]].

2. **Standard basis.** $\{T_w:w\in W\}$ is an $R$-basis of $H$: it spans by [[lem-hh-reduced-word-independence-and-length-multiplication]] and is $R$-linearly independent. Hence $H$ is free as an $R$-module and every element of $H$ has a unique expansion $\sum_wa_wT_w$ with $a_w\in R$ and all but finitely many $a_w$ zero.

4. **Base change.** For every commutative ring $R'$ and every ring homomorphism $\varphi:R\to R'$, the scalar extension $R'\otimes_RH$ is, as an $R'$-algebra, canonically isomorphic to the quotient of the free associative $R'$-algebra on $(T_s)_{s\in S}$ by the two-sided ideal generated by the images under $\varphi$ of the relations (Q) and (B) of [[def-hh-universal-coxeter-hecke-parameters-and-presentation]], and it is free as an $R'$-module with basis $(1\otimes T_w)_{w\in W}$. No flatness or freeness of $R'$ over $R$ is assumed, and no torsion-freeness or semisimplicity of $H$ or of its specialisations is claimed.

[Statement, introductory hypotheses and parts 2 and 4 (standard basis and its specialization)](https://alphabetamath.cc/item/thm-hh-generic-coxeter-hecke-standard-basis)

### Lean statement

Translation source: article. The owner designates the new English manuscript as the original article. Its local TeX and matching PDF agree in §1, p. 1, equations (1)–(2). The type uses the native type-A quotient, reduced-word basis, right-to-left permutation multiplication and inversion length. The supplied defect-report URL returned HTTP 404, leaving any correction for this endpoint unverified. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md authorizes reuse of existing owner proofs and accepts kernel versions with compilation and axiom evidence. The endpoint check used the compiled native TauCeti declarations on Lean 4.36.0-rc2, with axiom dependencies propext, Classical.choice and Quot.sound. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=1 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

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

Immediate external dependencies: CoxeterHeckePresentation, CoxeterHeckeLift, HeckeQuadratic, HeckeUnitQuadratic, HeckeBraidRelation, HeckeBasis, HeckeBasisValues, HeckeFaithfulRegularRepresentation, HeckeSimpleLift, HeckeLeftAscentMultiplication, HeckeLeftDescentMultiplication, HeckeRightAscentMultiplication, HeckeRightDescentMultiplication, TauCetiNativeHecke_T_sub_algebraMap_mul_T_add_algebraMap_eq_zero, TauCetiNativeHecke_T_mul_self, TauCetiNativeHecke_T_braid, TauCetiNativeHecke_commute_T, TauCetiNativeHecke_lift, TauCetiNativeHecke_lift_T, TauCetiNativeHecke_hom_ext, TauCetiNativeHecke_basisTw, TauCetiNativeHecke_coe_basisTw, TauCetiNativeHecke_Tw_wordProd, TauCetiPermutationCoxeterInversionLength, TauCetiNativeHecke_T_mul_Tw_of_not_isLeftDescent, TauCetiNativeHecke_T_mul_Tw_of_isLeftDescent, TauCetiNativeHecke_Tw_mul_T_of_not_isRightDescent, TauCetiNativeHecke_Tw_mul_T_of_isRightDescent (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/HeckeStandardBasisMultiplication.json), [proof](FusedCentrality/HeckeStandardBasisMultiplication.lean), [compilation evidence](evidence/HeckeStandardBasisMultiplication-compile.json).

## ParabolicSymmetrizer: Parabolic symmetrizer and corner unit

Main result; compiled and axiom-checked.

### Article

Set
\[
 e=Q_P^{-1}\sum_{p\in P}q^{\ell(p)}T_p.\tag{3}
\]
The usual two-term pairing in (2) gives $e^2=e$ and
$T_se=eT_s=qe$ for every simple generator of $P$.
Consequently $T_pe=eT_p=q^{\ell(p)}e$ for $p\in P$.
The fused algebra is the corner $e\mathcal H_m e$, with unit $e$.

[§1, p. 2, Eq. (3) and following paragraph](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Equation (3) and the following paragraph agree in the local TeX and PDF of the owner-designated English manuscript, §1, p. 2. The type uses the actual type-A Hecke algebra and its standard basis, Coxeter inversion length, the subgroup preserving the ordered consecutive blocks encoded by finSigmaFinEquiv, and Mathlib's corner ring of the idempotent. The supplied defect-report URL returned HTTP 404, so its contents and any correction for this endpoint could not be verified. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md authorizes reuse of the owner's verified Lean proofs and accepts kernel versions with compilation and axiom evidence. The statement was checked on Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem ParabolicSymmetrizer : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let P := TauCeti.fiberSubgroup block
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      (∀ i : Fin (m - 1), CoxeterSystem.simple cs i ∈ P →
        T i * e = (q : R) • e ∧ e * T i = (q : R) • e) ∧
      (∀ p : Equiv.Perm (Fin m), p ∈ P →
        Tw p * e = (q : R) ^ length p • e ∧
        e * Tw p = (q : R) ^ length p • e) ∧
      ∃ he : IsIdempotentElem e,
        (Subtype.val (1 : IsIdempotentElem.Corner he) : H) = e
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, BlockParameterUnits, ParabolicHeckeSubalgebra.

Existing repository dependencies: none.

Immediate external dependencies: ParabolicReducedWords, IdempotentCorner, FinSigmaFinLexicographicOrder, TauCetiNativePermutationRightDescent, TauCetiPermutationCoxeterInversionLength, FiberSubgroupCellPermutations, TauCetiFiberBlockPermutationAction, TauCetiSymmetricGroupPoincareSum, TauCetiParabolicEigenSumEnumeration, TauCetiParabolicEigenSumLeftGenerator, TauCetiParabolicEigenSumRightGenerator, TauCetiParabolicEigenSumLeftBasis, TauCetiParabolicEigenSumRightBasis, TauCetiParabolicEigenSumUnitIdempotence, MathlibNativeIdempotentCorner (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicSymmetrizer.json), [proof](FusedCentrality/ParabolicSymmetrizer.lean), [compilation evidence](evidence/ParabolicSymmetrizer-compile.json).

## ParabolicAntisymmetrizer: Antisymmetrizer sign action and parabolic centrality

Main result; compiled and axiom-checked.

### Article

Let $J=\mathfrak S_r\times\mathfrak S_{m-r}$ be the standard parabolic preserving
$\{1,\ldots,r\}$ and its complement. Define
\[
 a=a_r=\sum_{w\in\mathfrak S_r}(-q^{-1})^{\ell(w)}T_w.\tag{4}
\]
Pairing again gives $T_sa=aT_s=-q^{-1}a$ for simple $s\in\mathfrak S_r$.
It follows that $a$ is central in $\mathcal H_J$: its other factor has
generators distant from $T_1,\ldots,T_{r-1}$.

[§1, p. 2, Eq. (4) and following paragraph](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §1, p. 2, Eq. (4) and the following paragraph. The type retains the positive block sizes, r = N + 1 ≥ 2, and the unit hypotheses on q and Q_P from §1. The native parabolic eigen-sum on the first r positions is the signed standard-basis sum of Eq. (4). The generator indexing is zero-based, multiplication acts from right to left, and native Coxeter length counts inversions. The centrality clause includes membership in the actual parabolic Hecke subalgebra and commutation with each of its elements. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 directs reuse of existing owner proofs and accepts any Lean kernel version with compilation and axiom evidence. The type elaborated against the configured imports on Lean 4.36.0-rc2. The supplied defect-report URL returned HTTP 404, so a correction for this endpoint could not be verified from that report. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem ParabolicAntisymmetrizer : ∀ (R : Type _) [CommRing R] (q : Units R) (N : Nat),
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
    let samePart : Fin m → Fin m → Prop :=
      fun x y => (Fin.val x < r ↔ Fin.val y < r)
    let I : Set (Fin (m - 1)) :=
      {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
    let J : Set (Fin (m - 1)) :=
      {i | samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
    let HJ := TauCeti.TypeAHeckeAlgebra.parabolic q J
    let T := TauCeti.TypeAHeckeAlgebra.T (n := m) q
    let signWeight : R := -(↑(q⁻¹) : R)
    let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I signWeight
    (∀ i ∈ I, T i * a = signWeight • a ∧ a * T i = signWeight • a) ∧
    a ∈ HJ ∧ (∀ b : HJ, Commute a (b : H))
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, ParabolicHeckeSubalgebra.

Existing repository dependencies: none.

Immediate external dependencies: ParabolicReducedWords, AlgebraAdjoinInduction, TauCetiNativeHecke_T_mul_parabolicEigenSum, TauCetiNativeHecke_parabolicEigenSum_mul_T, TauCetiNativeHecke_parabolicEigenSum_mem_parabolic, TauCetiNativeHecke_parabolic_mono, TauCetiNativeParabolicReducedWords, TauCetiNativeHecke_commute_T, TauCetiNativeHecke_Tw_wordProd, TauCetiNativeHecke_parabolicEigenSum_eq_sum, MathlibNativeAlgebraAdjoinInduction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicAntisymmetrizer.json), [proof](FusedCentrality/ParabolicAntisymmetrizer.lean), [compilation evidence](evidence/ParabolicAntisymmetrizer-compile.json).

## FusedAntisymmetrizerIdentification: Positive braid lift and the source fused antisymmetrizer

Main result; compiled and axiom-checked.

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

[§1, p. 2, Eqs. (5)–(6) and their conventions](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF of the owner-designated English manuscript agree in §1, p. 2, Eqs. (5)–(6). The translation uses the native type-A Hecke algebra, right-to-left permutation composition, Coxeter inversion length and zero-based generator indices. It lists the braid factors in ascending block order and the generators within each factor in descending order, with empty products equal to one. The source element is the signed sum of the algebraic images of the fused braids in Crampé–Poulain d’Andecy §9, Eqs. (39)–(40) and Proposition 9.4. The sandwich uses the inverse in the Hecke algebra’s unit group. The relation to Guilhot–Poulain d’Andecy Eq. (51) and Definition 6.8 uses the unit scalar q to the power r(r−1)/2. The defect-report URL returned HTTP 404 and the public issue list was empty, so no correction for this endpoint could be verified. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s verified Lean proofs and accepts any kernel version with compilation and axiom evidence. The statement elaborated against the configured imports using the shared compilation slot on Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2 https://arxiv.org/pdf/2001.11372v1#page=40 https://arxiv.org/pdf/2602.20861v1#page=32 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem FusedAntisymmetrizerIdentification : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let S := CoxeterSystem.parabolic cs I
      letI : Fintype ↥S := Fintype.ofFinite ↥S
      let weight := fun w : ↥S => (-(↑(q⁻¹) : R)) ^ length (Subtype.val w)
      let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let braidLift : Units H :=
        List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let sourceFused : H := Finset.sum Finset.univ (fun w : ↥S =>
        weight w • (e * (↑braidLift : H) * Tw (Subtype.val w) * (↑(braidLift⁻¹) : H) * e))
      let longestLength := r * (r - 1) / 2
      let laterAntisymmetrizer : H := Finset.sum Finset.univ (fun w : ↥S =>
        let l := length (Subtype.val w)
        ((-1 : R) ^ l * (q : R) ^ (longestLength - l)) • Tw (Subtype.val w))
      let laterFused : H :=
        e * (↑braidLift : H) * laterAntisymmetrizer * (↑(braidLift⁻¹) : H) * e
      ∃ gamma : Equiv.Perm (Fin m),
        (∀ (x : Fin m) (hx : x.val < r), gamma x = first ⟨x.val, hx⟩) ∧
        StrictMonoOn gamma {x : Fin m | r ≤ x.val} ∧
        Tw gamma = (↑braidLift : H) ∧
        let Gamma : Units H :=
          IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
        let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
        sourceFused = X ∧
        laterAntisymmetrizer = (q : R) ^ longestLength • a ∧
        ((∀ h : H, Commute laterFused (e * h * e)) ↔
          (∀ h : H, Commute X (e * h * e)))
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, ParabolicSymmetrizer, ParabolicAntisymmetrizer, UniqueCollisionFreeDoubleCoset.

Existing repository dependencies: none.

Immediate external dependencies: HeckeReducedWordLift, HeckeLiftIsUnit, TauCetiPermutationCoxeterSimple, TauCetiNativeAdjacentTranspositionValues, TauCetiNativePermutationRightDescent, MathlibCoxeterRightAscentLength, FinSigmaFinLexicographicOrder, TauCetiNativeHecke_Tw_wordProd, TauCetiNativeHecke_val_unitT, TauCetiNativeHecke_isUnit_Tw, TauCetiNativeHecke_parabolicEigenSum_eq_sum, TauCetiNativeParabolicWords, TauCetiPermutationCoxeterInversionLength (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FusedAntisymmetrizerIdentification.json), [proof](FusedCentrality/FusedAntisymmetrizerIdentification.lean), [compilation evidence](evidence/FusedAntisymmetrizerIdentification-compile.json).

## BlockParameterUnits: Units from the block denominators

Main result; compiled and axiom-checked.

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

[§1, pp. 1–2, definition of Q_P and unit consequences after Theorem 1.1](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The owner request designates the new English manuscript as the original source. The local TeX and matching PDF agree in §1, pp. 1–2, on the definition of Q_P and its unit consequences after Theorem 1.1. The supplied defect-report URL returned HTTP 404, so no correction for this endpoint could be verified from it. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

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

Immediate external dependencies: ProductOfUnits, FinsetProductOfUnits (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BlockParameterUnits.json), [proof](FusedCentrality/BlockParameterUnits.lean), [compilation evidence](evidence/BlockParameterUnits-compile.json).

## RegularInductionDotEvaluation: Termwise admissible regular-induction dots and finite sums

Main result; compiled and axiom-checked.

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

[§2, pp. 2–3, regular-strand display and its dot and coupon conventions](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §2, pp. 2–3, on the regular induction strand from the trivial subgroup, the signed and averaging sums at q = 1, bottom-to-top composition of evaluated maps, and the separate Hecke coupons and averaging-idempotent image. The Lean type uses the left regular modules with their indicated right actions, the first-r and two-block parabolics, and the specialization that sends the standard Hecke basis to the group-algebra basis. The supplied defect-report URL returned HTTP 404. The repository issue list was empty, and any correction at the supplied URL remains unverified. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md authorizes verified owner proof reuse and retains Xiao's typed diagram conventions. The owner's compiled MackeyDiagrams.Dot.evalUp agrees with Mathlib right multiplication as an R-linear map in the owner build. The native endpoint type elaborated on Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem RegularInductionDotEvaluation : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let P := TauCeti.fiberSubgroup (fun x : Fin m =>
      (Equiv.symm (finSigmaFinEquiv (n := k)) x).1)
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let J : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strand i) < r ↔
          Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let WI := CoxeterSystem.parabolic cs I
      let WJ := CoxeterSystem.parabolic cs J
      let a := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I
        (-(↑(q⁻¹) : R))
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      letI : Fintype ↥WI := Fintype.ofFinite ↥WI
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ CoxeterSystem.length cs (Subtype.val p) • Tw (Subtype.val p))
      let A := MonoidAlgebra R W
      let basis := MonoidAlgebra.of R W
      let admissible := fun (K : Subgroup W) (g : W) =>
        ∀ j : ↥K, Commute (Subtype.val j) g
      let dot := fun (K : Subgroup W) (g : {g : W // admissible K g}) =>
        LinearMap.mulRight A (basis (Subtype.val g))
      let regularLabel : W → {g : W // admissible (⊥ : Subgroup W) g} :=
        fun g => ⟨g, fun j => by
          have hj : (j : W) = 1 := Subgroup.mem_bot.mp j.property
          exact hj.symm ▸ Commute.one_left g⟩
      let regularDot := fun g : W => dot (⊥ : Subgroup W) (regularLabel g)
      let sign := fun w : W => ((↑(Equiv.Perm.sign w) : Int) : R)
      let heckeCoupon := LinearMap.mulRight H
      let braidCoupon := fun w : W => heckeCoupon (Tw w)
      let eCoupon := heckeCoupon e
      let eImage := LinearMap.range eCoupon
      (∀ (K : Subgroup W) (g : {g : W // admissible K g}) (b : MonoidAlgebra R ↥K) (x : A),
        let includeK := MonoidAlgebra.mapDomainAlgHom R R (Subgroup.subtype K)
        dot K g (x * includeK b) = dot K g x * includeK b) ∧
      (∀ (g : W) (x : A), regularDot g x = x * basis g) ∧
      (∀ (n : Nat) (g : Fin n → W) (c : Fin n → R),
        Finset.sum Finset.univ (fun i => c i • regularDot (g i)) =
          LinearMap.mulRight A (Finset.sum Finset.univ (fun i => c i • basis (g i)))) ∧
      (∀ labels : List A,
        List.foldl (fun f b =>
          LinearMap.comp
            (Finsupp.sum (MonoidAlgebra.coeff b) (fun g c => c • regularDot g)) f)
          (LinearMap.id : A →ₗ[A] A) labels =
          LinearMap.mulRight A (List.prod labels)) ∧
      (∀ w : ↥WI,
        (∃ g : {g : W // admissible WJ g}, Subtype.val g = Subtype.val w) ↔
          ∀ j : ↥WJ, Commute (Subtype.val j) (Subtype.val w)) ∧
      (3 ≤ r → ∃ w : ↥WI, ∃ j : ↥WJ, ¬ Commute (Subtype.val j) (Subtype.val w)) ∧
      (q = 1 →
        QP = (Nat.card ↥P : R) ∧
        ∃ (hP : IsUnit (Nat.card ↥P : R)) (specialize : H ≃ₐ[R] A),
          (∀ w : W, specialize (Tw w) = basis w) ∧
          Finset.sum Finset.univ (fun w : ↥WI => sign (Subtype.val w) • regularDot (Subtype.val w)) =
            LinearMap.mulRight A (specialize a) ∧
          (↑((IsUnit.unit hP)⁻¹) : R) • Finset.sum Finset.univ
            (fun p : ↥P => regularDot (Subtype.val p)) =
            LinearMap.mulRight A (specialize e)) ∧
      (IsIdempotentElem e ∧
        LinearMap.comp (Submodule.subtype eImage) (LinearMap.rangeRestrict eCoupon) = eCoupon ∧
        LinearMap.comp (LinearMap.rangeRestrict eCoupon) (Submodule.subtype eImage) =
          (LinearMap.id : eImage →ₗ[H] eImage)) ∧
      (q ≠ 1 →
        (∀ (w : W) (x : H), braidCoupon w x = x * Tw w) ∧
        ∀ (K : Set (Fin (m - 1))) (c : H),
          let B := TauCeti.TypeAHeckeAlgebra.parabolic q K
          (∀ (b : B) (x : H), heckeCoupon c (x * (b : H)) = heckeCoupon c x * (b : H)) ↔
            ∀ b : B, Commute (b : H) c)
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, ParabolicSymmetrizer, ParabolicAntisymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: GroupAlgebraBasisProduct, RightMultiplicationLinearMap, RegularDotOwnerSingleton, RegularDotOwnerScopedSum, RegularDotOwnerLabelComposition, RegularDotHeckeGroupAlgebraSpecialization, RegularDotBlockSubgroupCardinality, RegularDotParabolicEigenSumExpansion, RegularDotPermutationSign (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RegularInductionDotEvaluation.json), [proof](FusedCentrality/RegularInductionDotEvaluation.lean), [compilation evidence](evidence/RegularInductionDotEvaluation-compile.json).

## TypedHeckeCurlEvaluation: Bimodule typing and evaluation of the Hecke curl

Main result; compiled and axiom-checked.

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

[§2, p. 3, Eq. (7), the right-curl figure, and the paragraph giving its precise typing](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local manuscript TeX and matching PDF agree in §2, p. 3, Eq. (7), the right-curl figure, and its typing paragraph. Xiao’s group-algebra transfer is the cited antecedent for the Hecke curl. The statement retains the block and unit hypotheses of §1, uses minimal representatives of the cosets dJ, and uses the positive standard-basis lift of the inverse permutation in the second tensor factor. The concrete balanced quotient carries commuting left and right actions, and the bundled cup, insertion, and cap satisfy both bimodule equivariance laws. Their composite is right multiplication by the displayed norm. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 directs reuse of checked owner proofs and accepts any Lean kernel version with compilation and axiom evidence. Under request ID BalancedTensorUniversalProperty, the quotient’s regular-action specialization was checked against the compiled owner theorem ModuleTensorUniversalProperty. The endpoint type elaborated on Lean 4.36.0-rc2 with axiom dependencies propext, Classical.choice, and Quot.sound. The supplied defect-report URL returned HTTP 404 and the repository’s issue list was empty, so any correction in that report remains unverified. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=3 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem TypedHeckeCurlEvaluation : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun i => ((q : R) ^ 2) ^ i)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let W := Equiv.Perm (Fin m)
    let cs := TauCeti.permCoxeterSystem m
    let I : Set (Fin (m - 1)) :=
      {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
    let samePart : Fin m → Fin m → Prop :=
      fun u v => (Fin.val u < r ↔ Fin.val v < r)
    let J : Set (Fin (m - 1)) := {i |
      samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
    let B := TauCeti.TypeAHeckeAlgebra.parabolic q J
    let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum
      (q := q) cs I (-(↑(q⁻¹) : R))
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let D := CoxeterSystem.IsMinimalCosetRep cs J
    letI : DecidablePred D := Classical.decPred D
    let DJ := Finset.filter D (Finset.univ : Finset W)
    let Z := Finset.sum DJ (fun d => Tw d * a * Tw (d⁻¹))
    let F := Finsupp (H × H) Int
    let gen : H × H → F := fun p => Finsupp.single p 1
    let K : AddSubgroup F := AddSubgroup.closure
      {x | (∃ (u u' v : H), x = gen (u + u', v) - gen (u, v) - gen (u', v)) ∨
        (∃ (u v v' : H), x = gen (u, v + v') - gen (u, v) - gen (u, v')) ∨
        (∃ (b : B) (u v : H), x = gen (u * b.val, v) - gen (u, b.val * v))}
    let Tensor := HasQuotient.Quotient F K
    let pure : H → H → Tensor := fun u v => QuotientAddGroup.mk' K (gen (u, v))
    let omega := Finset.sum DJ (fun d => pure (Tw d) (Tw (d⁻¹)))
    ∃ (left : H →+* AddMonoid.End Tensor)
      (right : MulOpposite H →+* AddMonoid.End Tensor),
      (∀ h u v, left h (pure u v) = pure (h * u) v) ∧
      (∀ h u v, right (MulOpposite.op h) (pure u v) = pure u (v * h)) ∧
      (∀ h k, Commute (left h) (right (MulOpposite.op k))) ∧
      (∀ h, left h omega = right (MulOpposite.op h) omega) ∧
      ∃ (cup : AddMonoidHom H Tensor) (coupon : AddMonoid.End Tensor)
        (cap : AddMonoidHom Tensor H),
        (∀ h, cup h = left h omega) ∧
        (∀ u v, coupon (pure u v) = pure (u * a) v) ∧
        (∀ u v, cap (pure u v) = u * v) ∧
        (∀ h k, cup (h * k) = left h (cup k) ∧
          cup (k * h) = right (MulOpposite.op h) (cup k)) ∧
        (∀ h x, coupon (left h x) = left h (coupon x) ∧
          coupon (right (MulOpposite.op h) x) = right (MulOpposite.op h) (coupon x)) ∧
        (∀ h x, cap (left h x) = h * cap x ∧
          cap (right (MulOpposite.op h) x) = cap x * h) ∧
        AddMonoidHom.comp cap (AddMonoidHom.comp coupon cup) = AddMonoidHom.mulRight Z
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, ParabolicAntisymmetrizer, RightCosetShuffleDichotomy, ParabolicHeckeSubalgebra, BalancedTensorUniversalProperty.

Existing repository dependencies: ParabolicHeckeRegisteredBalancedTensor.

Immediate external dependencies: HeckeQuadratic, HeckeGeneratorsAdjoin, AlgebraAdjoinInduction, TauCetiNativeHeckeLengthAdditiveProduct, TauCetiNativeHeckeParabolicGenerator, TauCetiNativeHeckeGeneratorsAdjoin, MathlibNativeAlgebraAdjoinInduction, MathlibCoxeterLeftSimpleLengthStep, MathlibCoxeterInversionLength (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TypedHeckeCurlEvaluation.json), [proof](FusedCentrality/TypedHeckeCurlEvaluation.lean), [compilation evidence](evidence/TypedHeckeCurlEvaluation-compile.json).

## ParabolicDoubleCosetMatrices: Parabolic double-coset matrices and block intersections

Main result; compiled and axiom-checked.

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

[§2, pp. 3–4, Eq. (8) and the definition of K_α; §4, pp. 4–5, definition of d_α](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §2, pp. 3–4, Eq. (8) and the definition of K_α, and in §4, pp. 4–5, on the increasing representative and its minimum length. The Lean type records the 2 × r matrix by its first row and reconstructs the second row by subtraction. The zero-based contiguous block coordinates preserve the manuscript’s block order and the Coxeter length is the inversion count. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s compiled Lean results. The local Lean 4.36.0-rc2 check used Mathlib.GroupTheory.DoubleCoset and confirmed that the owner’s ParabolicOrbitTableClassification pair-table clause specializes to margins k and (r, m − r). The supplied defect-report URL returned HTTP 404, so no correction for this endpoint could be verified there. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=3 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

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

Immediate external dependencies: DoubleCosetEquality, OwnerParabolicOrbitTableClassification, DoubleCosetEqualityNative, IncreasingFinsetEnumerationUnique, FinSigmaFinLexicographicOrder, TypeAPermutationRightDescent, TypeAPermutationLeftDescent, FiberCosetColorPullback, FiberSubgroupConjugation, FiberSubgroupPairIntersection, FiberSubgroupCellPermutations (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicDoubleCosetMatrices.json), [proof](FusedCentrality/ParabolicDoubleCosetMatrices.lean), [compilation evidence](evidence/ParabolicDoubleCosetMatrices-compile.json).

## ClassicalParabolicMackeyDecomposition: Classical parabolic Mackey bimodule decomposition

Main result; compiled and axiom-checked.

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

[§2, p. 4, the P–J diagram and its explicitly typed isomorphism (q = 1)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §2, pp. 3–4, on the count matrices and the displayed classical P–J bimodule isomorphism. The type uses the ordered representatives specified in §4, the intersection K_α, and the right embedding k ↦ d_α⁻¹ k d_α. It retains the ambient parameters from §1, with the unit hypothesis on Q_P specialized to the product of the block factorials. The balanced tensors are realized as free R-modules on balanced pairs of group elements, with both boundary actions and the summand multiplication map specified. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of Ian Xiao’s checked Lean declarations. The owner’s ring-generic balance relation and mixed multiplication suppliers were checked at their existing pins. The endpoint type, the inverse conjugation formula and the TauCeti standard-basis identification at q = 1 were checked at the native Lean 4.36.0-rc2 pins. The supplied defect-report URL returned HTTP 404, so a correction to this endpoint could not be verified there. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=4 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem ClassicalParabolicMackeyDecomposition : ∀ (R : Type*) [CommRing R] (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i)
    (_ : IsUnit (Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : R)))),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    let selected := fun (α : Counts) (i : Fin r) =>
      Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
    let balance := fun {U V L : Type} [Group U] [Group V] [Group L]
        (left : L →* U) (right : L →* V) =>
      show Setoid (U × V) from
        { r := fun x y => ∃ l : L, x.1 * left l⁻¹ = y.1 ∧ right l * x.2 = y.2
          iseqv := by
            constructor
            · intro x
              exact ⟨1, by simp, by simp⟩
            · rintro x y ⟨l, hl, hr⟩
              refine ⟨l⁻¹, ?_, ?_⟩
              · rw [← hl]
                simp [mul_assoc]
              · rw [← hr]
                simp [← mul_assoc]
            · rintro x y z ⟨l, hl, hr⟩ ⟨l', hl', hr'⟩
              refine ⟨l' * l, ?_, ?_⟩
              · rw [← hl', ← hl]
                simp [mul_assoc]
              · rw [← hr', ← hr]
                simp [mul_assoc] }
    let boundary := fun {U V L : Type} [Group U] [Group V] [Group L]
        (left : L →* U) (right : L →* V) (u : U) (v : V) =>
      Finsupp.lmapDomain R R
        (Quotient.map (sa := balance left right) (sb := balance left right)
          (fun x => (u * x.1, x.2 * v))
          (by
            rintro x y ⟨l, hl, hr⟩
            refine ⟨l, ?_, ?_⟩
            · change (u * x.1) * left l⁻¹ = u * y.1
              rw [mul_assoc, hl]
            · change right l * (x.2 * v) = y.2 * v
              rw [← mul_assoc, hr]))
    ∃ d : Counts → W,
      (∀ α : Counts,
        (∀ j : Fin 2, StrictMonoOn (d α) (A j : Set (Fin m))) ∧
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding (d α)) (A 0) = selected α i ∧
          B i ∩ Finset.map (Equiv.toEmbedding (d α)) (A 1) = B i \ selected α i)) ∧
      let conjugateJ := fun α : Counts =>
        Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj (d α))) J
      let K := fun α : Counts => P ⊓ conjugateJ α
      let left := fun α : Counts => Subgroup.inclusion (show K α ≤ P from inf_le_left)
      let right := fun α : Counts =>
        MonoidHom.comp
          (MulEquiv.toMonoidHom (MulEquiv.symm
            (MulEquiv.subgroupMap (MulAut.conj (d α)) J)))
          (Subgroup.inclusion (show K α ≤ conjugateJ α from inf_le_right))
      let ambientBalance := balance (MonoidHom.id W) (MonoidHom.id W)
      let summandBalance := fun α : Counts => balance (left α) (right α)
      let whole := Finsupp (Quotient ambientBalance) R
      let summand := fun α : Counts => Finsupp (Quotient (summandBalance α)) R
      letI : DecidableEq Counts := Classical.decEq Counts
      ∃ e : LinearEquiv (RingHom.id R) (DFinsupp summand) whole,
        (∀ (p : P) (j : J) (x : DFinsupp summand),
          e (DFinsupp.mapRange.linearMap
              (fun α => boundary (left α) (right α) p j) x) =
            boundary (MonoidHom.id W) (MonoidHom.id W) (p : W) (j : W) (e x)) ∧
        (∀ (α : Counts) (p : P) (j : J),
          e (DFinsupp.single α
              (Finsupp.single (Quotient.mk (summandBalance α) (p, j)) (1 : R))) =
            Finsupp.single
              (Quotient.mk ambientBalance ((p : W) * d α, (j : W))) (1 : R))
```

Immediate internal dependencies: ParabolicDoubleCosetMatrices, ParabolicHeckeSubalgebra, BalancedTensorUniversalProperty.

Existing repository dependencies: none.

Immediate external dependencies: GroupAlgebraBasisProduct, DoubleCosetEquality, DoubleCosetEqualityNative, OwnerMackeyPartitionOrthogonalityNative, OwnerMackeyOrthogonalDirectSumNative (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ClassicalParabolicMackeyDecomposition.json), [proof](FusedCentrality/ClassicalParabolicMackeyDecomposition.lean), [compilation evidence](evidence/ClassicalParabolicMackeyDecomposition-compile.json).

## ClosedMackeyComponentEvaluation: Evaluations of the closed Mackey components

Main result; compiled and axiom-checked.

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

[§2, p. 4, paragraph after the P–J isomorphism; Eq. (7), p. 3; Proposition 5.1, p. 6, for the total evaluation](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The owner-designated local TeX and matching PDF give the closed-component evaluations in §2, PDF page 4, with the typed cup and positive reversed lift in Eq. (7) and the total evaluation in Proposition 5.1, PDF page 6. The Lean type uses the ordered representatives from §4 for the count matrices in Eq. (8), the standard-basis projection on the first factor of the balanced cup at 1, and left regular extension to close each component between the two e projectors. It gives both equalities on the same regular-strand boundary and uses the algebra inverse of the positive braid lift in X. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 directs verified owner reuse and permits the native Lean 4.36.0-rc2 pins. The compiled owner balanced-tensor supplier ModuleTensorUniversalProperty has a checked connection under request ID BalancedTensorUniversalProperty. The endpoint type elaborated on those pins with propext, Classical.choice, and Quot.sound. The supplied defect-report URL returned HTTP 404 and the repository issue list was empty. Any correction in that report remains unverified. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=4 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem ClosedMackeyComponentEvaluation : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun t => ((q : R) ^ 2) ^ t)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let block := fun x : Fin m => (blockCoordinates x).1
      let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
      let blocks := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
      let parts := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
      let P := TauCeti.fiberSubgroup block
      let J := TauCeti.fiberSubgroup part
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let JIndices : Set (Fin (m - 1)) := {i |
        (Fin.val (TauCeti.BraidGroup.strand i) < r ↔
          Fin.val (TauCeti.BraidGroup.strandSucc i) < r)}
      let B := TauCeti.TypeAHeckeAlgebra.parabolic q JIndices
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      letI : Fintype P := Fintype.ofFinite P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : P =>
          (q : R) ^ CoxeterSystem.length cs (Subtype.val p) • Tw (Subtype.val p))
      let a : H := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum
        (q := q) cs I (-(↑(q⁻¹) : R))
      let D := CoxeterSystem.IsMinimalCosetRep cs JIndices
      letI : DecidablePred D := Classical.decPred D
      let DJ := Finset.filter D (Finset.univ : Finset W)
      let Z := Finset.sum DJ (fun w => Tw w * a * Tw (w⁻¹))
      let β := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let Counts := {α : Fin r → Nat //
        (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
      letI : Finite Counts := Finite.of_injective
        (fun α : Counts => fun i : Fin r =>
          (⟨α.val i, Nat.lt_succ_of_le (α.property.1 i)⟩ : Fin (k i + 1)))
        (fun _ _ h => Subtype.ext (funext (fun i =>
          congrArg Fin.val (congrFun h i))))
      letI : Fintype Counts := Fintype.ofFinite Counts
      let transversal : Counts := ⟨fun _ => 1, fun i => Nat.succ_le_of_lt (hk i), by
        simp⟩
      let selected := fun (α : Counts) (i : Fin r) =>
        Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (blocks i)
      let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
        DoubleCoset.mk P J
      letI : DecidableEq (DoubleCoset.Quotient (P : Set W) (J : Set W)) :=
        Classical.decEq _
      let F := Finsupp (H × H) Int
      let gen : H × H → F := fun p => Finsupp.single p 1
      let rels : AddSubgroup F := AddSubgroup.closure
        {x | (∃ (u u' v : H), x = gen (u + u', v) - gen (u, v) - gen (u', v)) ∨
          (∃ (u v v' : H), x = gen (u, v + v') - gen (u, v) - gen (u, v')) ∨
          (∃ (b : B) (u v : H), x = gen (u * b.val, v) - gen (u, b.val * v))}
      let Tensor := HasQuotient.Quotient F rels
      let pure : H → H → Tensor := fun u v => QuotientAddGroup.mk' rels (gen (u, v))
      let omega := Finset.sum DJ (fun w => pure (Tw w) (Tw (w⁻¹)))
      ∃ d : Counts → W,
        (∀ α : Counts,
          (∀ j : Fin 2, StrictMonoOn (d α) (parts j : Set (Fin m))) ∧
          (∀ i : Fin r,
            blocks i ∩ Finset.map (Equiv.toEmbedding (d α)) (parts 0) = selected α i ∧
            blocks i ∩ Finset.map (Equiv.toEmbedding (d α)) (parts 1) =
              blocks i \ selected α i)) ∧
        let Γ := IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs (d transversal))
        let X := e * (Γ : H) * a * (↑(Γ⁻¹) : H) * e
        let project := fun α : Counts =>
          Module.Basis.constr (TauCeti.TypeAHeckeAlgebra.basisTw q cs) R
            (fun w => if doubleCoset w = doubleCoset (d α) then Tw w else 0)
        let partialNorm := fun α : Counts =>
          Finset.sum (Finset.filter (fun w => doubleCoset w = doubleCoset (d α)) DJ)
            (fun w => e * Tw w * a * Tw (w⁻¹) * e)
        let eCoupon := LinearMap.mulRight H e
        ∃ (left : H →+* AddMonoid.End Tensor)
          (right : MulOpposite H →+* AddMonoid.End Tensor)
          (cup : AddMonoidHom H Tensor)
          (projectFirst : Counts → AddMonoid.End Tensor)
          (insert : AddMonoid.End Tensor)
          (cap : AddMonoidHom Tensor H)
          (component : Counts → LinearMap (RingHom.id H) H H),
          (∀ (h u v : H), left h (pure u v) = pure (h * u) v) ∧
          (∀ (h u v : H), right (MulOpposite.op h) (pure u v) = pure u (v * h)) ∧
          (∀ h k : H, Commute (left h) (right (MulOpposite.op k))) ∧
          (∀ h : H, cup h = left h omega) ∧
          (∀ h k : H,
            cup (h * k) = left h (cup k) ∧
            cup (k * h) = right (MulOpposite.op h) (cup k)) ∧
          (∀ (α : Counts) (u v : H),
            projectFirst α (pure u v) = pure (project α u) v) ∧
          (∀ u v : H, insert (pure u v) = pure (u * a) v) ∧
          (∀ u v : H, cap (pure u v) = u * v) ∧
          (∀ (h : H) (x : Tensor),
            insert (left h x) = left h (insert x) ∧
            insert (right (MulOpposite.op h) x) = right (MulOpposite.op h) (insert x)) ∧
          (∀ (h : H) (x : Tensor),
            cap (left h x) = h * cap x ∧
            cap (right (MulOpposite.op h) x) = cap x * h) ∧
          (∀ (α : Counts) (h : H),
            component α h = eCoupon (cap (insert (left (eCoupon h) (projectFirst α (cup 1)))))) ∧
          (∀ α : Counts, component α = LinearMap.mulRight H (partialNorm α)) ∧
          LinearMap.mulRight H (e * Z * e) = Finset.sum Finset.univ component ∧
          Finset.sum Finset.univ component = β • LinearMap.mulRight H X
```

Immediate internal dependencies: TypedHeckeCurlEvaluation, ParabolicLengthAdditiveDecomposition, ParabolicSymmetrizer, BalancedTensorUniversalProperty, ExactParabolicCompression, FusedAntisymmetrizerIdentification, ParabolicDoubleCosetMatrices.

Existing repository dependencies: ParabolicHeckeRegisteredBalancedTensor.

Immediate external dependencies: RightMultiplicationLinearMap, TauCetiNativeHecke_basisTw, TauCetiNativeHecke_coe_basisTw, TauCetiNativeHecke_Tw_mul_T_of_not_isRightDescent, TauCetiNativeHecke_Tw_mul_T_of_isRightDescent, FinSigmaFinLexicographicOrder, TauCetiNativeTwoBlockShuffleCriterion, TauCetiNativeTwoBlockShuffleUniqueness, RightMultiplicationLinearMapNative (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ClosedMackeyComponentEvaluation.json), [proof](FusedCentrality/ClosedMackeyComponentEvaluation.lean), [compilation evidence](evidence/ClosedMackeyComponentEvaluation-compile.json).

## CentralRelativeNorm: Central relative norm

Main result; compiled and axiom-checked.

### Article

Lemma 3.1 (Central relative norm). If $c\in\mathcal H_J$ commutes with $\mathcal H_J$, then
$\mathcal N_J^W(c)=\sum_{d\in D_J}T_dcT_{d^{-1}}$ commutes with every
element of $\mathcal H_m$.

where $D_J$ consists of minimal representatives of the right cosets
$W/J$. The positive reversed lift in (7) is the dual-basis
leg of the cup, not the algebra inverse.

[§3, Lemma 3.1 (lem:norm), p. 4; D_J and positive reversed lift in §2, Eq. (7), p. 3](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree on Lemma 3.1, §3, p. 4, with the conventions of §1 and Eq. (7) in §2. The type retains the block parameter and denominator hypotheses, takes the minimal representatives of the cosets dJ, and uses the positive standard-basis lift of the inverse permutation in the final factor. The supplied defect-report URL returned HTTP 404, so any correction there for this exact statement could not be verified. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of verified owner proofs and accepts other Lean kernel versions with compilation evidence. The endpoint type elaborated against the compiled native type-A APIs under Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=4 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem CentralRelativeNorm : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let cs := TauCeti.permCoxeterSystem m
    let samePart : Fin m → Fin m → Prop :=
      fun x y => (Fin.val x < r ↔ Fin.val y < r)
    let J : Set (Fin (m - 1)) := {j |
      samePart (TauCeti.BraidGroup.strand j) (TauCeti.BraidGroup.strandSucc j)}
    let Hj := TauCeti.TypeAHeckeAlgebra.parabolic q J
    let D := CoxeterSystem.IsMinimalCosetRep cs J
    letI : DecidablePred D := Classical.decPred D
    let DJ := Finset.filter D (Finset.univ : Finset (Equiv.Perm (Fin m)))
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    ∀ (c : Hj), (∀ b : Hj, Commute c b) →
      let norm := Finset.sum DJ (fun d => Tw d * c.val * Tw (d⁻¹))
      ∀ h : TauCeti.TypeAHeckeAlgebra R q m, Commute norm h
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, RightCosetShuffleDichotomy, ParabolicHeckeSubalgebra.

Existing repository dependencies: none.

Immediate external dependencies: HeckeQuadratic, HeckeGeneratorsAdjoin, AlgebraAdjoinInduction, TauCetiNativeHecke_T_mul_self, TauCetiNativeHeckeLengthAdditiveProduct, TauCetiNativeHeckeSimpleLift, TauCetiNativeHeckeParabolicGenerator, TauCetiNativeHeckeGeneratorsAdjoin, MathlibCoxeterLeftSimpleLengthStep, MathlibCoxeterInversionLength (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CentralRelativeNorm.json), [proof](FusedCentrality/CentralRelativeNorm.lean), [compilation evidence](evidence/CentralRelativeNorm-compile.json).

## RightCosetShuffleDichotomy: Minimal right-coset shuffles and the pair/fixed-coset dichotomy

Main result; compiled and axiom-checked.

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

[§3, p. 4, first paragraph of the proof of Lemma 3.1](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and PDF agree on the selected result in §3, p. 4, at the start of the proof of Lemma 3.1. The type retains r = N + 1 and m = ∑ kᵢ from §1 and uses zero-based positions, right-to-left composition, and TauCeti minimal representatives of cosets dJ. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s Lean proofs and accepts compilation and axiom evidence from any Lean kernel version. The supplied defect-report URL returned HTTP 404, so the report and any correction for this endpoint could not be verified. The type elaborated on the pinned Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=4 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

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

Immediate external dependencies: MinimalCosetSimpleDichotomy, MinimalRepresentativeDescents, TauCetiNativeTwoBlockShuffleCriterion, TauCetiPermutationCoxeterSimple, TauCetiNativeAdjacentTranspositionValues, TauCetiNativePermutationRightDescent, MathlibCoxeterRightAscentLength (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RightCosetShuffleDichotomy.json), [proof](FusedCentrality/RightCosetShuffleDichotomy.lean), [compilation evidence](evidence/RightCosetShuffleDichotomy-compile.json).

## ParabolicLengthAdditiveDecomposition: Length-additive parabolic decomposition and minimal representatives

Main result; compiled and axiom-checked.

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

[§4, pp. 4–5, Eq. (9) and surrounding text; §2, p. 4, for the Hecke bimodule interpretation](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and PDF agree in §4, pp. 4–5, Eq. (9) and its surrounding statement. The zero-based block coordinates preserve the manuscript’s block order, and the minimum predicates use the cosets wJ and uK. The reference in §2, p. 4 is expressed by the positive standard-basis factorization and the internal sum of double-coset spans, stable under left H_P and right H_J multiplication. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of verified owner proofs, including the compiled ParabolicOrbitTableClassification for the counts. The shared-slot Lean 4.36.0-rc2 check elaborated the statement and verified the triple-product connection to the native TauCeti length-additive multiplication theorem using only standard axioms. The supplied defect-report URL returned HTTP 404, and the repository’s public issue tracker contained no correction for this endpoint. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=4 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem ParabolicLengthAdditiveDecomposition : ∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let cs := TauCeti.permCoxeterSystem m
    let length := CoxeterSystem.length cs
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let B := fun i : Fin r => Finset.filter (fun x => block x = i) Finset.univ
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let PIndices : Set (Fin (m - 1)) :=
      {i | block (TauCeti.BraidGroup.strand i) = block (TauCeti.BraidGroup.strandSucc i)}
    let JIndices : Set (Fin (m - 1)) :=
      {i | part (TauCeti.BraidGroup.strand i) = part (TauCeti.BraidGroup.strandSucc i)}
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    let selected := fun (α : Counts) (i : Fin r) =>
      Finset.filter (fun x => (blockCoordinates x).2.val < α.val i) (B i)
    let cell := fun (w : W) (j : Fin 2) (i : Fin r) =>
      B i ∩ Finset.map (Equiv.toEmbedding w) (A j)
    let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) := DoubleCoset.mk P J
    let K := fun d : W => P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj d)) J
    let isMinimum := fun (L : Subgroup W) (u : W) =>
      ∀ v : W, v ∈ L → length u ≤ length (u * v)
    let isFactorization := fun (d w p j : W) =>
      p ∈ P ∧ isMinimum (K d) p ∧ j ∈ J ∧
      w = p * d * j ∧ length w = length p + length d + length j
    P = CoxeterSystem.parabolic cs PIndices ∧
    J = CoxeterSystem.parabolic cs JIndices ∧
    ∃ d : Counts → W,
      (∀ α : Counts,
        (∀ j : Fin 2, StrictMonoOn (d α) (A j : Set (Fin m))) ∧
        (∀ i : Fin r, cell (d α) 0 i = selected α i ∧ cell (d α) 1 i = B i \ selected α i) ∧
        (∀ w : W, doubleCoset w = doubleCoset (d α) ↔
          ∀ i : Fin r, Finset.card (cell w 0 i) = α.val i) ∧
        (∀ w : W, doubleCoset w = doubleCoset (d α) →
          length (d α) ≤ length w ∧ (length w = length (d α) → w = d α)) ∧
        (∀ w : W, doubleCoset w = doubleCoset (d α) →
          ∃ p j : W, isFactorization (d α) w p j) ∧
        (∀ w : W, (doubleCoset w = doubleCoset (d α) ∧ isMinimum J w) ↔
          ∃ u : W, u ∈ P ∧ isMinimum (K (d α)) u ∧
            w = u * d α ∧ length w = length u + length (d α))) ∧
      ∀ (R : Type*) [CommRing R] (q : Units R),
        let qInteger := fun j : Nat =>
          Finset.sum (Finset.range j) (fun a => ((q : R) ^ 2) ^ a)
        let QP := Finset.prod Finset.univ (fun i : Fin r =>
          Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
        IsUnit QP →
        let H := TauCeti.TypeAHeckeAlgebra R q m
        let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
        let HP : Subalgebra R H := TauCeti.TypeAHeckeAlgebra.parabolic q PIndices
        let HJ : Subalgebra R H := TauCeti.TypeAHeckeAlgebra.parabolic q JIndices
        let summand : Counts → Submodule R H := fun α =>
          Submodule.span R (Set.image Tw {w : W | doubleCoset w = doubleCoset (d α)})
        (∀ (α : Counts) (w p j : W), isFactorization (d α) w p j →
          Tw w = Tw p * Tw (d α) * Tw j) ∧
        ((q : R) ≠ 1 →
          iSupIndep summand ∧ iSup summand = (⊤ : Submodule R H) ∧
          ∀ (α : Counts) (x : H), x ∈ summand α →
            (∀ a : H, a ∈ HP → a * x ∈ summand α) ∧
            (∀ b : H, b ∈ HJ → x * b ∈ summand α))
```

Immediate internal dependencies: ParabolicDoubleCosetMatrices, ParabolicMinimalRepresentatives, HeckeStandardBasisMultiplication, ParabolicHeckeSubalgebra.

Existing repository dependencies: none.

Immediate external dependencies: HeckeLengthAdditiveProduct, TauCetiNativeTwoBlockParabolicSubgroup, TauCetiNativeTwoBlockParabolicRange, FinSigmaFinLexicographicOrder, DoubleCosetEqualityNative, TauCetiNativeMinimalRightFactor, TauCetiNativeMinimalRightFactorLength, TauCetiNativePermutationRightDescent, TypeAPermutationLeftDescent, TauCetiNativeParabolicRightDescentExistence, TauCetiNativeParabolicMinimumDescentCriterion, TauCetiNativeParabolicLeftLengthAdditivity, TauCetiNativeHeckeLengthAdditiveProduct, TauCetiNativeHeckeLinearIndependentTw, TauCetiNativeHeckeSpanRangeTw, MathlibIndependentDisjointSublatticeSums, TauCetiNativeHeckeLeftStableSpan, TauCetiNativeHecke_Tw_mul_T_of_not_isRightDescent, TauCetiNativeHecke_Tw_mul_T_of_isRightDescent (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicLengthAdditiveDecomposition.json), [proof](FusedCentrality/ParabolicLengthAdditiveDecomposition.lean), [compilation evidence](evidence/ParabolicLengthAdditiveDecomposition-compile.json).

## MackeyCollisionCancellation: Mackey collision cancellation

Main result; compiled and axiom-checked.

### Article

Lemma 4.1 (Mackey collision cancellation). If some $\alpha_i\ge2$, then
$eT_wa=0$ for every $w\in Pd_\alpha J$, and
$aT_ve=0$ for every $v\in Jd_\alpha^{-1}P$.

[§4, Lemma 4.1 (lem:collision), p. 5; Eq. (8), p. 3, and Eq. (9), p. 5, for the indexing and representatives](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree on Lemma 4.1 in §4, p. 5, with the parameters and symmetrizers of §1, the counts of Eq. (8), and the ordered representative preceding Eq. (9). The two conclusions use membership in P dα J and J dα⁻¹ P, expressed by their left and right subgroup factors. The supplied defect-report URL returned HTTP 404, and the repository issue list contained no correction for this lemma. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 prioritizes verified owner proofs and accepts kernel versions with retained compilation evidence. The statement elaborated with the configured imports on Lean 4.36.0-rc2 through the shared slot. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem MackeyCollisionCancellation : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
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
    let J := TauCeti.fiberSubgroup part
    let inDoubleCoset := fun (L K : Subgroup W) (d w : W) =>
      ∃ p ∈ L, ∃ j ∈ K, w = p * d * j
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let Counts := {α : Fin r → Nat //
        (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
      ∀ (α : Counts) (d : W),
        let selected := fun i : Fin r =>
          Finset.filter (fun x => Fin.val (blockCoordinates x).2 < Subtype.val α i) (B i)
        (∀ j : Fin 2, StrictMonoOn d (A j : Set (Fin m))) →
        (∀ i : Fin r,
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 0) = selected i ∧
          B i ∩ Finset.map (Equiv.toEmbedding d) (A 1) = B i \ selected i) →
        (∃ i : Fin r, 2 ≤ Subtype.val α i) →
        (∀ w : W, inDoubleCoset P J d w →
          e * Tw w * a = 0) ∧
        (∀ v : W, inDoubleCoset J P d⁻¹ v →
          a * Tw v * e = 0)
```

Immediate internal dependencies: ParabolicLengthAdditiveDecomposition, CollisionSimpleIntertwining, ParabolicSymmetrizer, ParabolicAntisymmetrizer, BlockParameterUnits, HeckeInversionAntiAutomorphism.

Existing repository dependencies: none.

Immediate external dependencies: HeckeLengthAdditiveProduct, IncreasingFinsetEnumerationUnique, TauCetiNativeHeckeLengthAdditiveProduct, TauCetiNativeHeckeSimpleLift, DoubleCosetEqualityNative, TauCetiNativeHeckeLiftMemParabolic (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/MackeyCollisionCancellation.json), [proof](FusedCentrality/MackeyCollisionCancellation.lean), [compilation evidence](evidence/MackeyCollisionCancellation-compile.json).

## CollisionSimpleIntertwining: Length-additive simple intertwining at a collision

Main result; compiled and axiom-checked.

### Article

Two consecutive selected entries in $B_i$ yield simple
transpositions $s\in P$ and $t\in\mathfrak S_r$ with
$s d_\alpha=d_\alpha t$, both length-additively.

[§4, p. 5, first paragraph of the proof of Lemma 4.1 (some α_i ≥ 2)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §4, p. 5, at the start of the proof of Lemma 4.1. The type uses the count margins of Eq. (8) and the increasing representative specified in §4. The zero-based Coxeter generators swap adjacent positions, and permutation multiplication acts right to left. The subgroup S fixes the complement of the first r positions pointwise, so it is the embedded symmetric group on those positions. Both length equalities use the native type-A Coxeter length. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s compiled results and accepts compilation and axiom evidence from any Lean kernel version. The proposition elaborated with the configured project imports on Lean 4.36.0-rc2. The supplied defect-report URL returned HTTP 404, so its contents and any correction to this endpoint could not be verified. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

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

Immediate external dependencies: TauCetiPermutationCoxeterSimple, TauCetiNativePermutationRightDescent, MathlibCoxeterRightAscentLength, TauCetiFiberSubgroupSwap, MathlibFinSigmaFinEquivApply (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CollisionSimpleIntertwining.json), [proof](FusedCentrality/CollisionSimpleIntertwining.lean), [compilation evidence](evidence/CollisionSimpleIntertwining-compile.json).

## HeckeInversionAntiAutomorphism: Hecke inversion anti-automorphism fixes e and a

Main result; compiled and axiom-checked.

### Article

The anti-automorphism $T_w\mapsto T_{w^{-1}}$ fixes $a$ and $e$,
and proves the other assertion.

[§4, p. 5, end of the proof of Lemma 4.1](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

Let $R$, $v_s$, $H$, $T_s$ be as in [[def-hh-universal-coxeter-hecke-parameters-and-presentation]], let $(S,m)$, $W$, $\ell$ be as in [[def-hh-coxeter-matrix-word-group-and-length]], and let $\{T_w:w\in W\}$ be the standard basis of $H$ ([[thm-hh-generic-coxeter-hecke-standard-basis]]).

1. **Reversal anti-involution.** There is a unique $R$-algebra anti-automorphism $\#:H\to H$ with $T_s^{\#}=T_s$ for all $s\in S$; it is an involution and satisfies $T_w^{\#}=T_{w^{-1}}$ for all $w\in W$.

[Statement, introductory hypotheses and part 1 (reversal anti-involution)](https://alphabetamath.cc/item/lem-hh-hecke-anti-involution-bar-and-normalization)

### Lean statement

Translation source: article. The local TeX and matching PDF agree on the selected result at the end of the proof of Lemma 4.1 in §4, p. 5. An R-algebra equivalence to the opposite algebra expresses the anti-automorphism taking each standard basis element to the lift of the inverse permutation and fixing the symmetrizer e and antisymmetrizer a of §1, Eqs. (3)–(4). The type keeps the positive block sizes, r = N + 1 ≥ 2, and the unit assumptions on q and Q_P, with right-to-left permutation multiplication and Coxeter inversion length. The supplied defect-report URL returned HTTP 404, and the repository issue index and endpoint search yielded no correction. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 prioritizes reuse of verified owner proofs and accepts compiler versions with retained evidence. The statement elaborated against the configured native imports on Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem HeckeInversionAntiAutomorphism : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun b => ((q : R) ^ 2) ^ b)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (blockCoordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ CoxeterSystem.length cs (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      ∃ reverse : AlgEquiv R H (MulOpposite H),
        (∀ w : W, reverse (Tw w) = MulOpposite.op (Tw w⁻¹)) ∧
        reverse a = MulOpposite.op a ∧ reverse e = MulOpposite.op e
```

Immediate internal dependencies: HeckeStandardBasisMultiplication, ParabolicSymmetrizer, ParabolicAntisymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: HeckeReversal, HeckeReversalOnBasis, TauCetiNativeHecke_T_mul_self, TauCetiNativeHecke_T_braid, TauCetiNativeHecke_commute_T, TauCetiNativeHecke_lift, TauCetiNativeHecke_lift_T, TauCetiNativeHecke_hom_ext, TauCetiNativeHecke_Tw_wordProd, TauCetiNativeHecke_parabolicEigenSum_eq_sum, MathlibCoxeterInversionLength, MathlibCoxeterReducedWordReverse, MathlibCoxeterWordProductReverse (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/HeckeInversionAntiAutomorphism.json), [proof](FusedCentrality/HeckeInversionAntiAutomorphism.lean), [compilation evidence](evidence/HeckeInversionAntiAutomorphism-compile.json).

## UniqueCollisionFreeDoubleCoset: Unique collision-free double coset and its minimum length

Main result; compiled and axiom-checked.

### Article

Since $\sum_i\alpha_i=r$ and there are $r$ blocks, the only
collision-free vector is $\alpha=(1,\ldots,1)$. Its minimal
representative is $\gamma$ of (5).
Thus no permutation of length less than $\ell(\gamma)$ belongs
to the surviving double coset.

[§4, p. 5, between Lemmas 4.1 and 4.2; see Eq. (8), p. 3, and Eq. (5), p. 2](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §4, p. 5, between Lemmas 4.1 and 4.2. The count-vector margins come from Eq. (8), and the ordered first-block-point shuffle comes from Eq. (5). The type uses zero-based contiguous block coordinates, the double cosets PγJ, and native type-A Coxeter length. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the compiled owner table-classification result for the count-table prerequisite. The proposition elaborated in the shared compilation slot on Lean 4.36.0-rc2. The supplied defect-report URL returned HTTP 404, and the repository’s public issue list contained no correction for this endpoint. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem UniqueCollisionFreeDoubleCoset : ∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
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
    let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
      DoubleCoset.mk P J
    let firstRow := fun (w : W) (i : Fin r) =>
      Finset.card (B i ∩ Finset.map (Equiv.toEmbedding w) (A 0))
    let Counts := {α : Fin r → Nat //
      (∀ i : Fin r, α i ≤ k i) ∧ Finset.sum Finset.univ α = r}
    (∀ α : Counts, (∀ i : Fin r, α.val i ≤ 1) ↔ (∀ i : Fin r, α.val i = 1)) ∧
    ∃ gamma : W,
      (∀ (x : Fin m) (hx : x.val < r),
        gamma x = finSigmaFinEquiv (n := k) ⟨⟨x.val, hx⟩, ⟨0, hk ⟨x.val, hx⟩⟩⟩) ∧
      (∀ j : Fin 2, StrictMonoOn gamma (A j : Set (Fin m))) ∧
      (∀ w : W, doubleCoset w = doubleCoset gamma ↔ ∀ i : Fin r, firstRow w i ≤ 1) ∧
      (∀ w : W, doubleCoset w = doubleCoset gamma →
        length gamma ≤ length w ∧ (length w = length gamma → w = gamma))
```

Immediate internal dependencies: ParabolicDoubleCosetMatrices, ParabolicLengthAdditiveDecomposition.

Existing repository dependencies: none.

Immediate external dependencies: FinSigmaFinLexicographicOrder, IncreasingFinsetEnumerationUnique (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/UniqueCollisionFreeDoubleCoset.json), [proof](FusedCentrality/UniqueCollisionFreeDoubleCoset.lean), [compilation evidence](evidence/UniqueCollisionFreeDoubleCoset-compile.json).

## InverseReplacementAfterSandwich: Inverse replacement after the sandwich

Main result; compiled and axiom-checked.

### Article

Lemma 4.2 (Inverse replacement after the sandwich). One has
\[
 a\Gamma^{-1}e=aT_{\gamma^{-1}}e,
 \qquad X=eT_\gamma aT_{\gamma^{-1}}e.
\]

[§4, Lemma 4.2 (lem:inverse), p. 5; §1, p. 2, Eqs. (5)–(6) for the algebra inverse and positive lift](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local English TeX and matching PDF agree on Lemma 4.2 in §4, p. 5, with the setup and Eqs. (3)–(6) in §1. The translation uses zero-based block coordinates and specifies γ by its ordered first-point images and its increasing restriction to the remaining points. Γ is the unit with value Tγ. The two equalities distinguish the algebra inverse of Γ from the positive basis lift T indexed by γ⁻¹. The supplied defect-report URL returned HTTP 404. The repository issue list and exact lemma-title search returned no correction. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 prioritizes verified owner proofs and accepts kernel versions with retained compilation and axiom evidence. The proposition elaborated against the configured imports through the shared slot on Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem InverseReplacementAfterSandwich : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      ∀ gamma : W,
        (∀ (x : Fin m) (hx : Fin.val x < r), gamma x = first ⟨Fin.val x, hx⟩) →
        StrictMonoOn gamma {x : Fin m | r ≤ Fin.val x} →
        let Gamma : Units H :=
          IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
        let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
        a * (↑(Gamma⁻¹) : H) * e = a * Tw (gamma⁻¹) * e ∧
        X = e * Tw gamma * a * Tw (gamma⁻¹) * e
```

Immediate internal dependencies: FusedAntisymmetrizerIdentification, InverseLiftLengthTriangularity, UniqueCollisionFreeDoubleCoset, MackeyCollisionCancellation, ParabolicDoubleCosetMatrices.

Existing repository dependencies: none.

Immediate external dependencies: SpanLeOfGenerators, TauCetiNativeTwoBlockShuffleCriterion, TauCetiNativeTwoBlockShuffleUniqueness, DoubleCosetEqualityNative, MathlibCoxeterInversionLength, SpanLeOfGeneratorsNative (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/InverseReplacementAfterSandwich.json), [proof](FusedCentrality/InverseReplacementAfterSandwich.lean), [compilation evidence](evidence/InverseReplacementAfterSandwich-compile.json).

## InverseLiftLengthTriangularity: Strict length bound for the difference of the inverse lifts

Main result; compiled and axiom-checked.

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

[§4, p. 5, proof of Lemma 4.2](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF give the strict length span inclusion in §4, p. 5, in the proof of Lemma 4.2. The type retains the §1 ring and block assumptions and specifies γ by its ordered first-point images and its increasing restriction to the remaining points. It uses zero-based coordinates, right-to-left permutation composition, and Coxeter inversion length. The unit representing Γ has value Tγ, so its inverse gives the algebra inverse in the difference, and T indexed by γ⁻¹ gives the positive lift. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 prioritizes verified owner proofs and accepts compiler versions with retained evidence. The proposition elaborated with the configured native imports in the shared compilation slot on Lean 4.36.0-rc2. The supplied defect-report URL returned HTTP 404. The public issue list and exact endpoint search yielded no correction. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem InverseLiftLengthTriangularity : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
    let H := TauCeti.TypeAHeckeAlgebra R q m
    let W := Equiv.Perm (Fin m)
    let cs := TauCeti.permCoxeterSystem m
    let length := CoxeterSystem.length cs
    let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
    ∀ gamma : W,
      (∀ (x : Fin m) (hx : Fin.val x < r), gamma x = first ⟨Fin.val x, hx⟩) →
      StrictMonoOn gamma {x : Fin m | r ≤ Fin.val x} →
      let Gamma : Units H :=
        IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
      (↑(Gamma⁻¹) : H) - Tw (gamma⁻¹) ∈
        Submodule.span R (Tw '' {v : W | length v < length gamma})
```

Immediate internal dependencies: FusedAntisymmetrizerIdentification, HeckeStandardBasisMultiplication.

Existing repository dependencies: none.

Immediate external dependencies: HeckeGeneratorInverse, HeckeReducedWordLift, HeckeRightAscentMultiplication, HeckeRightDescentMultiplication, TauCetiNativeHecke_Tw_wordProd, TauCetiNativeHecke_Tw_mul_T_of_not_isRightDescent, TauCetiNativeHecke_Tw_mul_T_of_isRightDescent, TauCetiNativeHecke_val_unitT, TauCetiNativeHecke_isUnit_Tw, MathlibCoxeterReducedWordReverse, MathlibCoxeterWordProductReverse, TauCetiNativeHecke_val_inv_unitT, TauCetiNativeHecke_Tw_one, MathlibCoxeterLengthMulSimple (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/InverseLiftLengthTriangularity.json), [proof](FusedCentrality/InverseLiftLengthTriangularity.lean), [compilation evidence](evidence/InverseLiftLengthTriangularity-compile.json).

## ExactParabolicCompression: Exact parabolic compression

Main result; compiled and axiom-checked.

### Article

Proposition 5.1 (Exact parabolic compression). With $Z$ as in (7),
\[
 eZe=\beta X,\qquad \beta=\prod_{i=1}^r[k_i]_{q^2}.\tag{10}
\]

[§5, Proposition 5.1 (prop:compression), Eq. (10), p. 6; Z in §2, Eq. (7), p. 3](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local English TeX and matching PDF agree on Proposition 5.1, §5, Eq. (10), with the hypotheses of §1 and the relative norm in Eq. (7). The type uses the actual type-A Hecke algebra, the positive standard-basis lift indexed by d⁻¹ in the norm over length minima in dJ, and the algebra inverse of the explicit positive braid word in Eqs. (5)–(6). The supplied defect-report URL returned HTTP 404. Repository issue searches for the proposition title and number found no matches, so any correction in the report remains unverified. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s compiled Lean proofs and accepts kernel versions with retained compilation evidence. The proposition type elaborated with the configured native imports in the shared compilation slot on Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem ExactParabolicCompression : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let samePart : Fin m → Fin m → Prop :=
        fun x y => (Fin.val x < r ↔ Fin.val y < r)
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let J : Set (Fin (m - 1)) :=
        {i | samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let isRepresentative := CoxeterSystem.IsMinimalCosetRep cs J
      letI : DecidablePred isRepresentative := Classical.decPred isRepresentative
      let DJ := Finset.filter isRepresentative (Finset.univ : Finset W)
      let Z : H := Finset.sum DJ (fun d => Tw d * a * Tw (d⁻¹))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units H := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
      let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      e * Z * e = beta • X
```

Immediate internal dependencies: CentralRelativeNorm, MackeyCollisionCancellation, UniqueCollisionFreeDoubleCoset, SurvivingNormSummand, ParabolicCurlPoincareIndex, ParabolicDoubleCosetMatrices, SurvivingParabolicIntersection, FusedAntisymmetrizerIdentification, ParabolicLengthAdditiveDecomposition.

Existing repository dependencies: none.

Immediate external dependencies: DoubleCosetEqualityNative, TauCetiNativeTwoBlockShuffleCriterion, TauCetiNativeTwoBlockShuffleUniqueness, TauCetiNativeTwoBlockParabolicSubgroup, TauCetiNativeHecke_isUnit_Tw, OwnerParabolicOrbitTableClassification (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ExactParabolicCompression.json), [proof](FusedCentrality/ExactParabolicCompression.lean), [compilation evidence](evidence/ExactParabolicCompression-compile.json).

## SurvivingParabolicIntersection: Surviving parabolic intersection and its right-coset representatives

Main result; compiled and axiom-checked.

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

[§5, p. 6, proof of Proposition 5.1, intersection and representatives after Eq. (10)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §5, p. 6, on the intersection and the representatives in the proof of Proposition 5.1. The shuffle is specified as in §1, Eq. (5), and length additivity is recorded for every minimal representative as in §4. Within the block-preserving subgroup P, fixing the first point of every block gives exactly the embedded product of the permutation groups on the block complements. The type uses zero-based coordinates, permutation multiplication acting right to left, and length minima in dJ and uK. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner's verified Lean suppliers and accepts any kernel version with retained compilation evidence. The statement elaborated on Lean 4.36.0-rc2 through the shared compilation slot with the compiled owner table-classification module available. The supplied defect-report URL returned HTTP 404. The public issue list contained no correction for this endpoint. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=5 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem SurvivingParabolicIntersection : ∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
    let firstPoint := fun i : Fin r => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
    let block := fun x : Fin m => (blockCoordinates x).1
    let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
    let A := fun j : Fin 2 => Finset.filter (fun x => part x = j) Finset.univ
    let P := TauCeti.fiberSubgroup block
    let J := TauCeti.fiberSubgroup part
    let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
    let doubleCoset : W → DoubleCoset.Quotient (P : Set W) (J : Set W) :=
      DoubleCoset.mk P J
    let isMinimum := fun (L : Subgroup W) (u : W) =>
      ∀ v : W, v ∈ L → length u ≤ length (u * v)
    ∃ gamma : W,
      (∀ (x : Fin m) (hx : x.val < r), gamma x = firstPoint ⟨x.val, hx⟩) ∧
      (∀ j : Fin 2, StrictMonoOn gamma (A j : Set (Fin m))) ∧
      let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
      K = P ⊓ fixingSubgroup W (Set.range firstPoint) ∧
      (∀ d : W, (doubleCoset d = doubleCoset gamma ∧ isMinimum J d) ↔
        ∃ u : W, u ∈ P ∧ isMinimum K u ∧ d = u * gamma) ∧
      ∀ u : W, u ∈ P → isMinimum K u →
        length (u * gamma) = length u + length gamma
```

Immediate internal dependencies: ParabolicDoubleCosetMatrices, ParabolicLengthAdditiveDecomposition, UniqueCollisionFreeDoubleCoset.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiFiberSubgroupMembership, TauCetiNativeParabolicLeftLengthAdditivity (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SurvivingParabolicIntersection.json), [proof](FusedCentrality/SurvivingParabolicIntersection.lean), [compilation evidence](evidence/SurvivingParabolicIntersection-compile.json).

## SurvivingNormSummand: Evaluation of an individual surviving norm summand

Main result; compiled and axiom-checked.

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

[§5, p. 6, proof of Proposition 5.1, display following the surviving intersection](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local English TeX and PDF agree on the displayed evaluation in §5, p. 6, in the proof of Proposition 5.1, with the definitions in §1, Eqs. (3)–(6). The type expresses the two equalities of that display for d = uγ with u of minimum Coxeter length in uK, where K = P ∩ γJγ⁻¹. It uses zero-based coordinates for the consecutive blocks and preserves the algebra inverse in X and the positive lifts indexed by inverse permutations in the norm summand. The supplied defect-report URL returned HTTP 404. The repository issue list and the summand issue search yielded no correction. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s verified proofs and accepts kernel versions with retained compilation evidence. The proposition elaborated on Lean 4.36.0-rc2 through the shared compilation slot. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=2 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem SurvivingNormSummand : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let first := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      ∀ gamma : W,
        (∀ (x : Fin m) (hx : Fin.val x < r), gamma x = first ⟨Fin.val x, hx⟩) →
        StrictMonoOn gamma {x : Fin m | r ≤ Fin.val x} →
        let Gamma : Units H :=
          IsUnit.unit (TauCeti.TypeAHeckeAlgebra.isUnit_Tw (q := q) cs gamma)
        let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
        let part := fun x : Fin m => if Fin.val x < r then (0 : Fin 2) else 1
        let J := TauCeti.fiberSubgroup part
        let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
        ∀ (u : W), u ∈ P → (∀ v : W, v ∈ K → length u ≤ length (u * v)) →
          let d := u * gamma
          let summand := e * Tw d * a * Tw (d⁻¹) * e
          let factored := e * Tw u * Tw gamma * a * Tw (gamma⁻¹) * Tw (u⁻¹) * e
          summand = factored ∧ factored = (q : R) ^ (2 * length u) • X
```

Immediate internal dependencies: SurvivingParabolicIntersection, InverseReplacementAfterSandwich, ParabolicSymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: HeckeLengthAdditiveProduct, TauCetiNativeHeckeLengthAdditiveProduct, TauCetiNativeTwoBlockShuffleCriterion, TauCetiNativeTwoBlockShuffleUniqueness (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SurvivingNormSummand.json), [proof](FusedCentrality/SurvivingNormSummand.lean), [compilation evidence](evidence/SurvivingNormSummand-compile.json).

## ParabolicCurlPoincareIndex: Weighted transversal count and closed parabolic curl index

Main result; compiled and axiom-checked.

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

[§5, p. 6, last display of the proof of Proposition 5.1 and the following paragraph](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §5, p. 6 on the weighted P/K sum in the proof of Proposition 5.1 and the following closed-curl evaluation. The type uses the manuscript’s block-complement description of the surviving intersection K, with first points fixed inside P. It indexes the sum by Coxeter-length minima in the cosets uK and records the ordinary subgroup index and its specialization at q = 1. It retains the §1 coefficient-ring and denominator-unit hypotheses. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md authorizes checked owner proof reuse and accepts any kernel version with compilation evidence. The endpoint type elaborated on the native Lean 4.36.0-rc2 pins through the shared compilation slot. The supplied defect-report URL returned HTTP 404, and the repository issue list was empty. Any correction in the report remains unverified. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem ParabolicCurlPoincareIndex : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun t => ((q : R) ^ 2) ^ t)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    IsUnit QP →
      let W := Equiv.Perm (Fin m)
      let blockCoordinates := Equiv.symm (finSigmaFinEquiv (n := k))
      let firstPoint := fun i : Fin r => finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let block := fun x : Fin m => (blockCoordinates x).1
      let P := TauCeti.fiberSubgroup block
      let K := P ⊓ fixingSubgroup W (Set.range firstPoint)
      let length := CoxeterSystem.length (TauCeti.permCoxeterSystem m)
      let isRepresentative := fun u : W =>
        u ∈ P ∧ ∀ v : W, v ∈ K → length u ≤ length (u * v)
      letI : DecidablePred isRepresentative := Classical.decPred isRepresentative
      let representatives := Finset.filter isRepresentative (Finset.univ : Finset W)
      let weightedIndex := Finset.sum representatives (fun u => (q : R) ^ (2 * length u))
      let β := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      weightedIndex = β ∧
        Subgroup.relIndex K P = Finset.prod Finset.univ k ∧
        ((q : R) = 1 → weightedIndex = (Subgroup.relIndex K P : R))
```

Immediate internal dependencies: SurvivingParabolicIntersection, TypeACoxeterPresentationAndLength, ParabolicLengthAdditiveDecomposition.

Existing repository dependencies: none.

Immediate external dependencies: FiniteProductOfSums, TauCetiPermutationCoxeterInversionLength, FinSigmaFinLexicographicOrder, TauCetiNativeMinimalCosetUniqueness, MathlibNativeFiniteProductOfSums, TauCetiNativeTwoBlockParabolicSubgroup, TauCetiNativeTwoBlockParabolicRange, TauCetiNativeTwoBlockParabolicSetMembership (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicCurlPoincareIndex.json), [proof](FusedCentrality/ParabolicCurlPoincareIndex.lean), [compilation evidence](evidence/ParabolicCurlPoincareIndex-compile.json).

## EvaluatedStackedMapCommutation: Stacked-map commutation on the regular induction strand

Main result; compiled and axiom-checked.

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

[§5, p. 6, proof of Theorem 1.1 and the subsequent equality of evaluated stacked maps (regular 𝓗_m–R boundary)](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local manuscript TeX and matching PDF agree on the displayed stacked-map identity after the proof of Theorem 1.1 in §5, p. 6. The same coefficient ring, unit parameters and arbitrary positive N + 1 ≥ 2 block sizes apply. The range of h ↦ e * h * e is the corner. Each coupon is right multiplication on the left regular Hecke module with right R-scalar action, and each stack applies its lower coupon first. The display uses the actual inverse of the positive braid lift in X and the positive basis lift of d⁻¹ in Z. Ring.inverse beta is the inverse of the unit beta supplied by the manuscript’s block-unit hypotheses. The owner’s input.request retains Xiao’s typed evaluation and distinguishes Hecke coupons from ordinary group-element dots. The post-Step 2 clarification and OWNER-DIRECTION.md items 3–4 authorize reuse of verified owner proofs and accept kernel versions with retained compilation evidence. The supplied defect-report URL returned HTTP 404, and repository issue searches for the endpoint title and internal ID found no matches. Any correction in the inaccessible report remains unverified. The proposition type elaborated in the shared slot on Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=6 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem EvaluatedStackedMapCommutation : ∀ (R : Type*) [CommRing R] (q : Units R) (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let m := Finset.sum Finset.univ k
    let qInteger := fun j : Nat =>
      Finset.sum (Finset.range j) (fun n => ((q : R) ^ 2) ^ n)
    let QP := Finset.prod Finset.univ (fun i : Fin r =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
    ∀ (hQP : IsUnit QP),
      let H := TauCeti.TypeAHeckeAlgebra R q m
      let W := Equiv.Perm (Fin m)
      let cs := TauCeti.permCoxeterSystem m
      let length := CoxeterSystem.length cs
      let Tw : W → H := TauCeti.TypeAHeckeAlgebra.Tw q cs
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H := (↑((IsUnit.unit hQP)⁻¹) : R) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : R) ^ length (Subtype.val p) • Tw (Subtype.val p))
      let samePart : Fin m → Fin m → Prop :=
        fun x y => (Fin.val x < r ↔ Fin.val y < r)
      let I : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let J : Set (Fin (m - 1)) :=
        {i | samePart (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)}
      let a : H :=
        TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs I (-(↑(q⁻¹) : R))
      let isRepresentative := CoxeterSystem.IsMinimalCosetRep cs J
      letI : DecidablePred isRepresentative := Classical.decPred isRepresentative
      let DJ := Finset.filter isRepresentative (Finset.univ : Finset W)
      let Z : H := Finset.sum DJ (fun d => Tw d * a * Tw (d⁻¹))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units H := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H := e * (↑Gamma : H) * a * (↑(Gamma⁻¹) : H) * e
      let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let Rmul := LinearMap.mulRight H
      let eZe := e * Z * e
      ∀ y ∈ Set.range (fun h : H => e * h * e),
        LinearMap.comp (Rmul y) (Rmul X) =
          Ring.inverse beta • LinearMap.comp (Rmul y) (Rmul eZe) ∧
        Ring.inverse beta • LinearMap.comp (Rmul y) (Rmul eZe) =
          Ring.inverse beta • LinearMap.comp (Rmul eZe) (Rmul y) ∧
        Ring.inverse beta • LinearMap.comp (Rmul eZe) (Rmul y) =
          LinearMap.comp (Rmul X) (Rmul y)
```

Immediate internal dependencies: FullCentrality, TypedHeckeCurlEvaluation, ExactParabolicCompression, BlockParameterUnits.

Existing repository dependencies: none.

Immediate external dependencies: RightMultiplicationLinearMap, MathlibNativeRightMultiplicationLinearMap (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/EvaluatedStackedMapCommutation.json), [proof](FusedCentrality/EvaluatedStackedMapCommutation.lean), [compilation evidence](evidence/EvaluatedStackedMapCommutation-compile.json).

## ClassicalCentralSubsetSum: Central sum of classical subset antisymmetrizers

Main result; compiled and axiom-checked.

### Article

For clarity we give the shorter group-algebra argument in the
original, undeformed diagram language.
For every $r$-element subset $S\subseteq\{1,\ldots,m\}$ define
$A_S=\sum_{w\in\mathfrak S(S)}\operatorname{sgn}(w)w$ and
$C_r=\sum_{|S|=r}A_S$. These are finite scoped sums of
admissible regular-strand dots. Conjugation sends $A_S$ to
$A_{gS}$; hence $C_r$ is central in $\mathbb C[W]$.

[§6, p. 7, definitions of A_S and C_r and centrality in ℂ[W]](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local TeX and matching PDF agree in §6, p. 7. The type retains r = N + 1 ≥ 2, the positive block sizes, and the §1 denominator unit hypothesis specialized at q = 1 to the product of block factorials in Complex. Zero-based Fin m labels the m strands. Permutations supported in S form the embedded symmetric group on S, and each signed basis term labels an admissible dot on regular induction from the trivial subgroup. The conclusion is centrality of the sum over all r-element subsets in the complex group algebra. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner's checked Lean proofs and accepts any kernel version with compilation evidence. The type elaborated on the native Lean 4.36.0-rc2 pins. The supplied defect-report URL returned HTTP 404 and the repository issue list was empty, so any correction in that report remains unverified. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=7 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem ClassicalCentralSubsetSum : ∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i)
    (_ : IsUnit (Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex)))),
    let m := Finset.sum Finset.univ k
    let W := Equiv.Perm (Fin m)
    let A := MonoidAlgebra Complex W
    let A_S : Finset (Fin m) → A := fun S =>
      Finset.sum
        (Finset.filter (fun w : W => Equiv.Perm.support w ⊆ S) Finset.univ)
        (fun w => MonoidAlgebra.single w ((Equiv.Perm.sign w : Int) : Complex))
    let C_r : A :=
      Finset.sum (Finset.powersetCard r (Finset.univ : Finset (Fin m))) A_S
    ∀ x : A, Commute C_r x
```

Immediate internal dependencies: RegularInductionDotEvaluation.

Existing repository dependencies: none.

Immediate external dependencies: PermutationSignProduct, GroupAlgebraBasisProduct, PermutationSupportConjugationNative, RegularDotPermutationSign, GroupAlgebraBasisProductNative (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ClassicalCentralSubsetSum.json), [proof](FusedCentrality/ClassicalCentralSubsetSum.lean), [compilation evidence](evidence/ClassicalCentralSubsetSum-compile.json).

## ClassicalSubsetSandwich: Classical collision cancellation and transversal sandwich

Main result; compiled and axiom-checked.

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

[§6, p. 7, paragraph before the classical compression display](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local English TeX and matching PDF agree on §6, p. 7, through the sentence equating the transversal sandwiches with X at q = 1. The group algebra is over Complex. Zero-based Fin indices represent the consecutive blocks in §1, Q_P specializes to the product of the block factorials, and the generator product in Eq. (5) specializes to the permutation whose group-algebra basis unit and inverse occur in X. The type encodes the signed sums with termwise eligible labels on the regular induction strand from the trivial subgroup, using the prepared owner diagram semantics and transporting the evaluated maps to the complex group algebra. The supplied defect-report URL returned HTTP 404. The public repository issue list was empty and the exact endpoint ID returned no matches in the repository issue search, so any correction in the supplied report remains unverified. The owner clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s verified Lean work and accepts kernel versions backed by compilation evidence. The type elaborated through the shared compilation slot on the native Lean 4.36.0-rc2 pins. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=7 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem ClassicalSubsetSandwich : ∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
    let QP := Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex))
    ∀ (hQP : IsUnit QP),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let A := MonoidAlgebra Complex W
      let basis := MonoidAlgebra.of Complex W
      let block := fun x : Fin m => (Equiv.symm (_root_.finSigmaFinEquiv (n := k)) x).1
      let P := TauCeti.fiberSubgroup block
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : A := (↑((IsUnit.unit hQP)⁻¹) : Complex) •
        Finset.sum Finset.univ (fun p : ↥P => basis (Subtype.val p))
      let subsets := Finset.powersetCard r (Finset.univ : Finset (Fin m))
      let supported := fun S : Finset (Fin m) =>
        Finset.filter (fun w : W => Equiv.Perm.support w ⊆ S) Finset.univ
      let sign := fun w : W => ((Equiv.Perm.sign w : Int) : Complex)
      let A_S : Finset (Fin m) → A := fun S =>
        Finset.sum (supported S) (fun w => MonoidAlgebra.single w (sign w))
      let C_r : A := Finset.sum subsets A_S
      let initial := Finset.filter (fun x : Fin m => x.val < r) Finset.univ
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let gamma : W :=
        List.prod (List.map (CoxeterSystem.simple (TauCeti.permCoxeterSystem m)) word)
      let X : A := e * basis gamma * A_S initial * basis (gamma⁻¹) * e
      let act := fun (g : W) (S : Finset (Fin m)) => Finset.image (fun x => g x) S
      let collision := fun S : Finset (Fin m) =>
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ block x = block y
      let transversal := fun S : Finset (Fin m) =>
        ∀ i : Fin r, ∃! x : Fin m, x ∈ S ∧ block x = i
      let G : Subgroup W := ⊤
      let regular : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup W) G :=
        MackeyDiagrams.ConjEmbedding.ofConjugator (1 : W) (fun _ => Subgroup.mem_top _)
      let subsetLabel : Finset (Fin m) → MackeyDiagrams.DotLabel Complex regular regular :=
        fun S => Finset.sum (supported S) (fun w =>
          Finsupp.single (OwnerReuse.regularSourceDot regular ⟨w, Subgroup.mem_top w⟩) (sign w))
      let totalLabel := Finset.sum subsets subsetLabel
      let transport : (↥G →₀ Complex) ≃ₗ[Complex] A :=
        LinearEquiv.trans
          (Finsupp.domLCongr (R := Complex) (MulEquiv.toEquiv (Subgroup.topEquiv (G := W))))
          (LinearEquiv.symm (MonoidAlgebra.coeffLinearEquiv Complex))
      let toAlgebra : (↥G →₀ Complex) →ₗ[Complex] A := LinearEquiv.toLinearMap transport
      let fromAlgebra : A →ₗ[Complex] (↥G →₀ Complex) :=
        LinearEquiv.toLinearMap (LinearEquiv.symm transport)
      let evaluate : MackeyDiagrams.DotLabel Complex regular regular → A →ₗ[Complex] A :=
        fun label =>
          let drawing := MackeyDiagrams.DotLabel.upDrawing label
          let eval : (↥G →₀ Complex) →ₗ[Complex] (↥G →₀ Complex) :=
            MackeyDiagrams.Biset.Hom.toLinearMap
              (MackeyDiagrams.ScopedDiagram.eval (MackeyDiagrams.LabelledDrawing.interpret drawing))
          LinearMap.comp toAlgebra (LinearMap.comp eval fromAlgebra)
      let compress := fun label =>
        LinearMap.comp (LinearMap.mulRight Complex e)
          (LinearMap.comp (evaluate label) (LinearMap.mulRight Complex e))
      (∀ S ∈ subsets, evaluate (subsetLabel S) = LinearMap.mulRight Complex (A_S S)) ∧
      evaluate totalLabel = LinearMap.mulRight Complex C_r ∧
      (∀ (g : W) (S : Finset (Fin m)), S ∈ subsets →
        basis g * A_S S * basis (g⁻¹) = A_S (act g S)) ∧
      (∀ x : A, Commute C_r x) ∧
      (∀ S ∈ subsets, collision S → e * A_S S * e = 0) ∧
      (∀ S ∈ subsets, ¬ collision S → transversal S) ∧
      (∀ S T : Finset (Fin m), transversal S → transversal T →
        ∃ p : ↥P, act (Subtype.val p) S = T) ∧
      (∀ S ∈ subsets, transversal S →
        e * A_S S * e = X ∧ compress (subsetLabel S) = LinearMap.mulRight Complex X)
```

Immediate internal dependencies: ClassicalCentralSubsetSum, FusedAntisymmetrizerIdentification, ParabolicSymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: PermutationSignSwap, GroupAlgebraBasisProduct, ClassicalSandwichOwnerDotBasis, FiberSubgroupCellPermutations, TauCetiFiberSubgroupSwap, PermutationSupportConjugationNative, RegularDotPermutationSign (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ClassicalSubsetSandwich.json), [proof](FusedCentrality/ClassicalSubsetSandwich.lean), [compilation evidence](evidence/ClassicalSubsetSandwich-compile.json).

## ClassicalParabolicCompression: Classical parabolic compression

Main result; compiled and axiom-checked.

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

[§6, p. 7, classical compression display and following paragraph](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The local English TeX and matching PDF agree in §6, p. 7, on the classical compression identity. The type uses the complex group algebra at q = 1, with r = N + 1 ≥ 2, positive consecutive block sizes, and the §1 denominator specialized to the product of block factorials. The signed sum uses permutations supported on each r-element subset. The permutation in X is the group specialization of the ordered generator product in Eq. (5). The scalar is the stated transversal count and ordinary finite curl index. The Mackey intersection fixes the first point in each block within P, as in §5. The defect-report URL returned HTTP 404. The public issue list was empty and an exact endpoint ID search found no issue. Any correction in the supplied report remains unverified. The post-Step 2 clarification in input.request and OWNER-DIRECTION.md items 3–4 authorizes reuse of the owner’s verified Lean proofs and accepts any kernel version backed by compilation and axiom evidence. Lean 4.36.0-rc2 elaborated the proposition through the shared compilation slot. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=7 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/OWNER-DIRECTION.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem ClassicalParabolicCompression : ∀ (N : Nat),
  let r := N + 1
  ∀ (_ : 2 ≤ r) (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
    let QP := Finset.prod Finset.univ (fun i : Fin r => (Nat.factorial (k i) : Complex))
    ∀ (hQP : IsUnit QP),
      let m := Finset.sum Finset.univ k
      let W := Equiv.Perm (Fin m)
      let A := MonoidAlgebra Complex W
      let basis := MonoidAlgebra.of Complex W
      let block := fun x : Fin m => (Equiv.symm (_root_.finSigmaFinEquiv (n := k)) x).1
      let firstPoint := fun i : Fin r => _root_.finSigmaFinEquiv (n := k) ⟨i, ⟨0, hk i⟩⟩
      let P := TauCeti.fiberSubgroup block
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : A := (↑((IsUnit.unit hQP)⁻¹) : Complex) •
        Finset.sum Finset.univ (fun p : ↥P => basis (Subtype.val p))
      let subsets := Finset.powersetCard r (Finset.univ : Finset (Fin m))
      let supported := fun S : Finset (Fin m) =>
        Finset.filter (fun w : W => Equiv.Perm.support w ⊆ S) Finset.univ
      let sign := fun w : W => ((Equiv.Perm.sign w : Int) : Complex)
      let A_S : Finset (Fin m) → A := fun S =>
        Finset.sum (supported S) (fun w => MonoidAlgebra.single w (sign w))
      let C_r : A := Finset.sum subsets A_S
      let initial := Finset.filter (fun x : Fin m => x.val < r) Finset.univ
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let gamma : W :=
        List.prod (List.map (CoxeterSystem.simple (TauCeti.permCoxeterSystem m)) word)
      let X : A := e * basis gamma * A_S initial * basis (gamma⁻¹) * e
      let part := fun x : Fin m => if x.val < r then (0 : Fin 2) else 1
      let J := TauCeti.fiberSubgroup part
      let K := P ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj gamma)) J
      let transversal := fun S : Finset (Fin m) =>
        ∀ i : Fin r, ∃! x : Fin m, x ∈ S ∧ block x = i
      letI : DecidablePred transversal := Classical.decPred transversal
      let beta := Finset.prod Finset.univ k
      e * C_r * e = (beta : Complex) • X ∧
      K = P ⊓ _root_.fixingSubgroup W (Set.range firstPoint) ∧
      Subgroup.relIndex K P = beta ∧
      Finset.card (Finset.filter transversal subsets) = beta
```

Immediate internal dependencies: ClassicalSubsetSandwich, ParabolicCurlPoincareIndex, FusedAntisymmetrizerIdentification, SurvivingParabolicIntersection.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ClassicalParabolicCompression.json), [proof](FusedCentrality/ClassicalParabolicCompression.lean), [compilation evidence](evidence/ClassicalParabolicCompression-compile.json).

## OneDimensionalIdealNormalization: One-dimensional ideal generator normalization correction

Main result; compiled and axiom-checked.

### Article

There is a harmless normalization wording error in
[1, proof of Proposition 9.5(1)]: a nonzero generator of a
one-dimensional ideal is a nonzero scalar multiple of a minimal
central idempotent; it need not itself be idempotent.
For example $1-s\in\mathbb C[\mathfrak S_2]$ satisfies $(1-s)^2=2(1-s)$.
The source's centrality conclusion is unaffected.

[§7, p. 7, wording correction to the proof of [1, Proposition 9.5(1)] and example](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/16af9ef448fa44a9702d115c419ee5007c56cd68/english/fused-antisymmetrizer-centrality.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The owner designates the new English manuscript as the original article. Its local TeX and matching PDF agree in §7, p. 7 on the normalization correction and the complex group-algebra example. The semisimple-algebra setting comes from arXiv:2001.11372v1, proof of Proposition 9.5(1), which the manuscript cites for the wording correction. The supplied defect-report URL returned HTTP 404, and the plan provides no portal source for this endpoint. [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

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

Immediate external dependencies: SemisimpleIdealIdempotent, GroupAlgebraBasisProduct, SemisimpleIdealIdempotentNative, FinrankOneSpanningVectorNative, FinrankSingletonSpanNative, GroupAlgebraBasisProductNative (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/OneDimensionalIdealNormalization.json), [proof](FusedCentrality/OneDimensionalIdealNormalization.lean), [compilation evidence](evidence/OneDimensionalIdealNormalization-compile.json).

## TypeACoxeterPresentationAndLength: Type-A Coxeter presentation and inversion length

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

4. **Type A.** Let $n\ge2$, $S=\{s_1,\dots,s_{n-1}\}$ and $m(s_i,s_j):=3$ if $|i-j|=1$, $m(s_i,s_j):=2$ if $|i-j|>1$ (a Coxeter matrix of type $A_{n-1}$). Then $s_i\mapsto(i\ i+1)$ extends to an isomorphism $W\to S_n$ (the letters $1,\dots,n$ carry the library's symmetric group by the order-preserving identification with $\{0,\dots,n-1\}$, under which $(i\ i+1)$ is the adjacent transposition $(i-1\ i)$), and for every $w\in W$,
$$\ell(w)=\operatorname{inv}\bigl(\varphi(w)\bigr),$$
the inversion number of the corresponding permutation ([[def-inversions-inversion-number-and-sign]]). In particular a word in the $s_i$ is reduced if and only if its length equals the inversion number of its value.

[Statement, part 4 (Type A)](https://alphabetamath.cc/item/thm-hh-parabolic-minimal-representatives-and-length-additivity)

### Lean statement

Translation source: portal. Alphabeta Math item thm-hh-parabolic-minimal-representatives-and-length-additivity, Statement, part 4 (Type A), supplies the endpoint because item.article is null. CoxeterMatrix.A encodes the stated matrix, and the swap on Fin n exchanges the zero-based indices i and i+1, corresponding to the one-based letters i+1 and i+2. The new manuscript’s TeX and matching PDF give context in §1. The supplied defect-report URL returned HTTP 404, so its contents could not be reviewed. The post-Step 2 owner clarification in input.request authorizes reuse of the owner’s Lean proofs and accepts kernel versions with compilation and axiom evidence. A local check on the pinned Lean 4.36.0-rc2 used TauCeti’s permutation Coxeter system and inversion-length theorem and reported the axioms propext, Classical.choice, and Quot.sound. https://alphabetamath.cc/item/thm-hh-parabolic-minimal-representatives-and-length-additivity https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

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

Immediate external dependencies: CoxeterSystemOfExchange, CoxeterSystemOfExchangeSimple, TauCetiPermutationCoxeterSystem, TauCetiPermutationCoxeterSimple, TauCetiCoxeterLengthMap, TauCetiCoxeterLengthSameSimples, TauCetiPermutationCoxeterInversionLength (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TypeACoxeterPresentationAndLength.json), [proof](FusedCentrality/TypeACoxeterPresentationAndLength.lean), [compilation evidence](evidence/TypeACoxeterPresentationAndLength-compile.json).

## ParabolicMinimalRepresentatives: Unique one-sided parabolic coset minima and length additivity

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $(W,S)$ be a Coxeter system with finite $S$, presented by a Coxeter matrix, and let $\ell$ be word length in $S$. Let $\rho$ be its canonical real reflection representation on $V=\mathbb R^S$, with basis $(e_s)_{s\in S}$, root system $\Phi=\{\rho(w)e_s:w\in W,s\in S\}$ and positive roots $\Phi_+$, the roots with nonnegative basis coordinates. For $I,K\subseteq S$, write $W_I=\langle I\rangle$, $V_I=\operatorname{span}\{e_i:i\in I\}$, $\Phi_I=\{\rho(u)e_i:u\in W_I,i\in I\}$ and $\Phi_I^+=\Phi_I\cap\Phi_+$.

Every set $xW_I=\{xu:u\in W_I\}$ has a unique element $d$ of minimum length, and $x=du$ with $u\in W_I$ and $\ell(x)=\ell(d)+\ell(u)$.

[Statement, Coxeter setup and minimum and factorization clause for xW_I](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-prop-parabolic-minimum-interface-artin-tits-prerequisites)

### Lean statement

Translation source: portal. The selected endpoint has no manuscript statement. The source is the Coxeter setup and the minimum and length-additive factorization clause for xW_I in the Alphabeta Math item “Parabolic root subsystems and unique coset minima”. The local root-space definitions use finitely supported real coordinates, which are all real coordinates for finite S. The post-Step2 owner clarification in input.request and OWNER-DIRECTION.md authorizes reuse of the owner’s Lean proofs and accepts any kernel version with compilation and axiom evidence. The type elaborated on the native Lean 4.36.0-rc2 pin, where the registered TauCeti right-factor declarations had standard axiom dependencies. The supplied defect-report URL returned HTTP 404, so its contents could not be reviewed. https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-prop-parabolic-minimum-interface-artin-tits-prerequisites https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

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

Immediate external dependencies: MinimalRightFactor, MinimalLeftFactor, MinimalRightFactorLength, MinimalLeftFactorLength, TauCetiNativeMinimalRightFactor, TauCetiNativeMinimalRightFactorLength, TauCetiNativeMinimalCosetUniqueness (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicMinimalRepresentatives.json), [proof](FusedCentrality/ParabolicMinimalRepresentatives.lean), [compilation evidence](evidence/ParabolicMinimalRepresentatives-compile.json).

## ParabolicHeckeSubalgebra: Parabolic Hecke subalgebras, induction, and restriction

Prerequisite; compiled and axiom-checked.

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

Translation source: portal. The plan selects the Definition in Alphabeta Math item def-hh-parabolic-hecke-subalgebra-and-induced-module. The translation uses the ambient odd-edge classes for both presentations over the same Laurent coefficient ring, with the portal's right cosets W_J d and left cosets d W_J. Its fields identify the constructed image with the span of the parabolic standard basis and give both finitely supported coordinate expansions. Induction uses the actual balanced quotient with left H-action, and restriction pulls the action back along the inclusion on the original module. The structural proof obligation explicitly takes the endpoint's Finite S instance and requires no finiteness of W. Lean 4.36.0-rc2 elaborated the type and value with the named proof obligations as parameters. The proofs of those obligations remain for Step 4, including the generic unequal-parameter basis and freeness obligations. The post-Step 2 owner clarification in input.request and OWNER-DIRECTION.md authorizes reuse of the owner's Lean proofs and accepts kernel versions with compilation and axiom evidence. The exact owner tensor connection is recorded under the BalancedTensorUniversalProperty request ID. The supplied defect-report URL returned HTTP 404, so its contents could not be assessed. https://alphabetamath.cc/item/def-hh-parabolic-hecke-subalgebra-and-induced-module https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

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

Existing repository dependencies: ParabolicHeckeRegisteredBalancedTensor.

Immediate external dependencies: CoxeterHeckeLift, ParabolicGroupHomRange, ParabolicGroupHomInjective, ParabolicGroupHomLength, HeckeBasisValues, ParabolicReducedWords, ParabolicHeckeComponentCharacterLift, ParabolicHeckeNativeRegularOperators, ParabolicHeckeNativeStrongExchange, ParabolicHeckeNativeMatsumoto, ParabolicHeckeSpanningTemplate, ParabolicHeckeEvaluationTemplate, ParabolicHeckeNativeRestrictedSystem, ParabolicHeckeNativeRightCosets, ParabolicHeckeNativeLeftCosets, TauCetiNativeMinimalRightFactorLength, ParabolicHeckeCurryCoordinates (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicHeckeSubalgebra.json), [proof](FusedCentrality/ParabolicHeckeSubalgebra.lean), [compilation evidence](evidence/ParabolicHeckeSubalgebra-compile.json).

## BalancedTensorUniversalProperty: Universal property of the tensor product for balanced maps into abelian groups

Prerequisite; compiled and axiom-checked.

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

Translation source: portal. The plan selects the Statement of Alphabeta Math’s “Universal property of the tensor product for balanced maps into abelian groups” (thm-universal-property-of-module-tensor-products) as this prerequisite. The type uses the portal’s additive quotient by the two additivity relations and the scalar balance relation, with a right action encoded as a module over MulOpposite R. Under the post-Step2 owner clarification in input.request and OWNER-DIRECTION.md, the statement reuses Ian Xiao’s ModuleTensorUniversalProperty from mackey-bimodule-diagrams-lean. The owner’s unchanged proof body compiled for this type on the native Lean 4.36.0-rc2 pins and the axiom check reported propext, Classical.choice, and Quot.sound. The supplied defect-report URL returned HTTP 404, so its contents could not be reviewed. https://alphabetamath.cc/item/thm-universal-property-of-module-tensor-products https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/prerequisite-omissions-and-potential-defects [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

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

## HeckeCanonicalTraceDuality: Canonical Hecke trace, exact dual bases and nondegeneracy

Main result; compiled and axiom-checked.

### Article

In this section $K$ and the parameters are as in
Theorem~\ref{thm:kernel}. The ordinary Hecke algebras and their Young
parabolic subalgebras are split semisimple in this range
\cite[\S\S3.1,4.2]{CP}. Their simple modules are the seminormal
modules $V_\lambda$ indexed by partitions; $\ell(\lambda)$ denotes the number of nonzero rows. We use only the elementary
restriction calculation below, not a conjectural generator theorem.

Write $\tau_m(T_w)=\delta_{w,1}$. Its multiplication pairing satisfies
\begin{equation}\label{eq:trace-dual}
 \tau_m(T_vT_{w^{-1}})=\delta_{v,w}.
\end{equation}
For completeness, give the standard basis the symmetric bilinear form
$(T_v,T_w)=\delta_{v,w}$. The matrix of left multiplication by a
simple generator on each ascent/descent pair is
$\left(\begin{smallmatrix}0&1\\1&q-q^{-1}\end{smallmatrix}\right)$,
so it is self-adjoint for this \emph{bilinear} form; no positivity or
complex conjugation is used. Reversing a reduced word gives
$(ab,c)=(b,a^*c)$, where $T_w^*=T_{w^{-1}}$.
Taking $c=1$ proves \eqref{eq:trace-dual}.
It also proves $\tau_m(xy)=\tau_m(yx)$ and nondegeneracy.
The restriction to $B=\HH_r\otimes\HH_{m-r}$ is exactly
$\tau_r\otimes\tau_{m-r}$.

[Section7.1, Eq.(11) and its proof, pp.7–8](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The reviewed kernel manuscript, §7.1, equation (11), specifies the identity-coordinate trace, the pairing with the positive basis lift of the inverse permutation, symmetry, nondegeneracy, and restriction along the standard adjacent-block inclusion. The defect report matches the local copy and lists no correction for this endpoint. The owner direction in input.request confirms the original complex specializations, including q = ±1, and the indeterminate over ℂ. The restriction uses strand counts r and s with m = r + s, including the empty spectator s = 0. The type elaborated through the shared compilation slot in the assigned Lean 4.37.0-rc1 kernel workspace and at the Lean 4.36.0-rc2 baseline. The kernel check identifies the identity-coordinate map definitionally with the audited TauCeti canonical trace. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=7 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem HeckeCanonicalTraceDuality : let traceFacts := fun (K : Type) [Field K] (q : Units K) =>
  let H := fun m : Nat => TauCeti.TypeAHeckeAlgebra K q m
  let Tw := fun m : Nat => TauCeti.TypeAHeckeAlgebra.Tw q (TauCeti.permCoxeterSystem m)
  let τ := fun m : Nat =>
    Module.Basis.coord
      (TauCeti.TypeAHeckeAlgebra.basisTw q (TauCeti.permCoxeterSystem m)) 1
  (∀ m : Nat,
    (∀ w : Equiv.Perm (Fin m), τ m (Tw m w) = if w = 1 then (1 : K) else 0) ∧
    (∀ v w : Equiv.Perm (Fin m),
      τ m (Tw m v * Tw m (w⁻¹)) = if v = w then (1 : K) else 0) ∧
    (∀ x y : H m, τ m (x * y) = τ m (y * x)) ∧
    (∀ x : H m, (∀ y : H m, τ m (x * y) = 0) ↔ x = 0)) ∧
  (∀ r s : Nat,
    let ι : TensorProduct K (H r) (H s) →ₐ[K] H (r + s) :=
      Algebra.TensorProduct.lift
        (TauCeti.TypeAHeckeAlgebra.castAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.natAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.commute_castAdd_natAdd (R := K) (q := q))
    LinearMap.comp (τ (r + s)) (AlgHom.toLinearMap ι) =
      LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid K K))
        (TensorProduct.map (τ r) (τ s)))
(∀ q : Units Complex,
  (∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d = 1 → (q : Complex) ^ 2 = 1) →
  traceFacts Complex q) ∧
traceFacts (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
```

Immediate internal dependencies: HeckeStandardBasisMultiplication.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiKernel_canonicalTrace_Tw, TauCetiKernel_canonicalTrace_Tw_mul_Tw, TauCetiKernel_canonicalTrace_mul_comm, TauCetiKernel_forall_canonicalTrace_mul_eq_zero_iff, TauCetiKernel_castAdd_T, TauCetiKernel_natAdd_T, TauCetiKernel_commute_castAdd_natAdd, TauCetiKernel_finSumPerm_transposition_one, TauCetiKernel_finSumPerm_one_transposition, TauCetiKernel_permCoxeterSystem_simple, TauCetiKernel_permCoxeterSystem_length_finSumPerm, TauCetiKernel_Tw_wordProd, TauCetiKernel_Tw_mul_Tw, TauCetiKernel_coe_basisTw, TauCetiKernel_finSumPerm_mul, TauCetiKernel_finSumPermHom_apply, TauCetiKernel_finSumPermHom_injective, TauCetiKernel_finSumPerm_one (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/HeckeCanonicalTraceDuality.json), [proof](FusedCentrality/HeckeCanonicalTraceDuality.lean), [compilation evidence](evidence/HeckeCanonicalTraceDuality-compile.json).

## SplitSymmetricTraceWeights: Nonzero Schur weights of a split semisimple symmetric trace

Main result; compiled and axiom-checked.

### Article

Let $A$ be any finite-dimensional split semisimple $K$-algebra with a
nondegenerate symmetric trace $\tau$. Write
\[
 A\cong\bigoplus_\lambda\End_K(V_\lambda),\qquad
 \tau=\sum_\lambda s_\lambda^{-1}\operatorname{tr}_{V_\lambda}.
\]
A trace functional on a full matrix algebra is a scalar multiple of its
matrix trace: off-diagonal matrix units are commutators and all diagonal
matrix units have the same trace. Nondegeneracy forces each coefficient
to be nonzero. Thus the Schur elements $s_\lambda$ are units in $K$.
This observation supplies all their nonvanishing needed here; no hook
product formula is being assumed.

[Section7.1, unnumbered split trace and nonvanishing result, p.8](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The reviewed TeX and PDF agree in §7.1, p. 8. The split decomposition is a finite product of full matrix algebras in chosen bases, and the inverse coefficients of the ordinary block traces are Schur elements in the unit group of K. The defect-report page returned HTTP 503. Its raw GitHub copy matched the checked-in report and lists no defect for this endpoint. The owner direction in input.request selects the combined manuscript and the pinned Lean 4.37.0-rc1 kernel workspace for SplitSymmetricTraceWeights. The type elaborated there and separately on Lean 4.36.0-rc2 through the shared slot. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=8 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem SplitSymmetricTraceWeights : ∀ {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    {Λ : Type*} [Fintype Λ] {d : Λ → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)]
    (split : A ≃ₐ[K] (∀ i, Matrix (d i) (d i) K))
    (τ : A →ₗ[K] K),
    (∀ a b : A, τ (a * b) = τ (b * a)) →
    (∀ a : A, (∀ b : A, τ (a * b) = 0) → a = 0) →
    ∃ s : Λ → Kˣ, ∀ a : A,
      τ a = Finset.sum Finset.univ
        (fun i => (↑(s i) : K)⁻¹ * Matrix.trace (split a i))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibSplitTraceSingleMulSame, MathlibSplitTraceSingleMulNe, MathlibSplitTraceStdBasisSingle, MathlibSplitTraceSingleDiagonal, MathlibSplitTraceSingleOffDiagonal (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SplitSymmetricTraceWeights.json), [proof](FusedCentrality/SplitSymmetricTraceWeights.lean), [compilation evidence](evidence/SplitSymmetricTraceWeights-compile.json).

## MatrixUnitHigmanTrace: Matrix-unit evaluation of the closed trace coupon

Main result; compiled and axiom-checked.

### Article

Let $A$ be any finite-dimensional split semisimple $K$-algebra with a
nondegenerate symmetric trace $\tau$. Write
\[
 A\cong\bigoplus_\lambda\End_K(V_\lambda),\qquad
 \tau=\sum_\lambda s_\lambda^{-1}\operatorname{tr}_{V_\lambda}.
\]
A trace functional on a full matrix algebra is a scalar multiple of its
matrix trace: off-diagonal matrix units are commutators and all diagonal
matrix units have the same trace. Nondegeneracy forces each coefficient
to be nonzero. Thus the Schur elements $s_\lambda$ are units in $K$.
This observation supplies all their nonvanishing needed here; no hook
product formula is being assumed.

\begin{lemma}[Matrix-unit evaluation of a closed trace coupon]\label{lem:higman}
For any $\tau$-dual bases $(x_j),(y_j)$ put
$C_A(b)=\sum_jx_jby_j$. This expression is independent of the chosen
dual bases and satisfies
\[
 C_A(b)|_{V_\lambda}
   =s_\lambda\operatorname{tr}_{V_\lambda}(b)\Id_{V_\lambda}.
\]
\end{lemma}
\begin{proof}
The tensor $\sum_jx_j\otimes y_j$ is the inverse tensor of the
nondegenerate trace pairing, so it is basis independent. In the
$\lambda$ block choose matrix units $E_{ij}$. Their trace-duals are
$s_\lambda E_{ji}$, and
$\sum_{i,j}E_{ij}bE_{ji}=\operatorname{tr}(b)\Id$.
\end{proof}
This is a direct evaluation of a cup, an insertion coupon, and a cap,
in the typed sense of Section~\ref{sec:diagrams}. We compute the evaluated
map; no additional graphical slide is postulated.

[Lemma7.1 and proof, p.8](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The reviewed TeX and PDF agree on Lemma 7.1, p. 8. The supplied defect report lists no statement defect for this lemma. The finite product of full matrix algebras represents the split decomposition in chosen bases, and the Schur elements are units with inverse coefficients in the trace formula. Basis independence compares any two trace-dual pairs, including pairs with different finite index types. The owner direction in input.request retains the generic symmetric-algebra scope and assigns the endpoint to the Lean 4.37.0-rc1 kernel workspace. The type elaborated there and independently on Lean 4.36.0-rc2 through the shared compilation slot. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=8 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem MatrixUnitHigmanTrace : ∀ {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    {Λ : Type*} [Fintype Λ] {d : Λ → Type*}
    [∀ ℓ, Fintype (d ℓ)] [∀ ℓ, DecidableEq (d ℓ)] [∀ ℓ, Nonempty (d ℓ)]
    (split : A ≃ₐ[K] (∀ ℓ, Matrix (d ℓ) (d ℓ) K))
    (τ : A →ₗ[K] K) (s : Λ → Kˣ),
    (∀ a b : A, τ (a * b) = τ (b * a)) →
    (∀ a : A, (∀ b : A, τ (a * b) = 0) → a = 0) →
    (∀ a : A, τ a = Finset.sum Finset.univ
      (fun ℓ => (↑(s ℓ) : K)⁻¹ * Matrix.trace (split a ℓ))) →
    ∀ {ι : Type*} [Fintype ι] (x y : Module.Basis ι K A),
      (∀ j, τ (x j * y j) = 1) →
      (∀ i j, i ≠ j → τ (x i * y j) = 0) →
      ∀ b : A,
        let C : A := Finset.sum Finset.univ (fun j => x j * b * y j)
        (∀ {κ : Type*} [Fintype κ] (x' y' : Module.Basis κ K A),
          (∀ j, τ (x' j * y' j) = 1) →
          (∀ i j, i ≠ j → τ (x' i * y' j) = 0) →
          C = Finset.sum Finset.univ (fun j => x' j * b * y' j)) ∧
        (∀ ℓ, split C ℓ =
          ((↑(s ℓ) : K) * Matrix.trace (split b ℓ)) • (1 : Matrix (d ℓ) (d ℓ) K))
```

Immediate internal dependencies: SplitSymmetricTraceWeights.

Existing repository dependencies: none.

Immediate external dependencies: AlphabetaMatrixUnitTracePairing, AlphabetaMatrixUnitCasimir, MathlibSplitTraceStdBasisSingle (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/MatrixUnitHigmanTrace.json), [proof](FusedCentrality/MatrixUnitHigmanTrace.lean), [compilation evidence](evidence/MatrixUnitHigmanTrace-compile.json).

## RelativeNormCharacterFormula: Relative-norm character formula with primitive matrix idempotents

Main result; compiled and axiom-checked.

### Article

In this section $K$ and the parameters are as in
Theorem~\ref{thm:kernel}. The ordinary Hecke algebras and their Young
parabolic subalgebras are split semisimple in this range
\cite[\S\S3.1,4.2]{CP}. Their simple modules are the seminormal
modules $V_\lambda$ indexed by partitions; $\ell(\lambda)$ denotes the number of nonzero rows. We use only the elementary
restriction calculation below, not a conjectural generator theorem.

\begin{lemma}[Relative-norm character formula]\label{lem:norm-character}
Let $H=\HH_m$, $B=\HH_r\otimes\HH_{m-r}$, and let $D$ be the
minimal representatives of the right cosets $dJ$. For $c\in Z(B)$
write $c_\mu$ for its scalar on a simple $B$-module $U_\mu$, and
write $s^B_\mu$ for its Schur element. If $m_{\lambda\mu}$ is the
multiplicity of $U_\mu$ in $V_\lambda|_B$, then
\[
 \left(\sum_{d\in D}T_dcT_{d^{-1}}\right)\Big|_{V_\lambda}
  =s_\lambda\sum_\mu
     \frac{m_{\lambda\mu}c_\mu}{s^B_\mu}\Id_{V_\lambda}.
\]
\end{lemma}
\begin{proof}
Every $w\in\Sym_m$ factors uniquely and length-additively as $w=du$
with $d\in D$, $u\in J$. Equation~\eqref{eq:trace-dual} gives, for
$b\in B$,
\[
 C_H(b)=\sum_{d,u}T_dT_ubT_{u^{-1}}T_{d^{-1}}
       =\Norm_B^H(C_B(b)).
\]
Choose a primitive \emph{matrix} idempotent $f_\mu=E_{11}$ in the
$\mu$ block of $B$, and denote its central block identity by $z_\mu$.
Lemma~\ref{lem:higman} gives $C_B(f_\mu)=s^B_\mu z_\mu$.
On $V_\lambda$ the trace of $f_\mu$ is $m_{\lambda\mu}$, since
it has rank one on each copy of $U_\mu$ and rank zero on every
other constituent. A second application of the lemma proves
$\Norm_B^H(z_\mu)|_{V_\lambda}=
(s_\lambda/s^B_\mu)m_{\lambda\mu}\Id$.
Expand $c=\sum_\mu c_\mu z_\mu$.
Notice that no factor $\dim U_\mu$ remains.
All $T_{d^{-1}}$ here are positive basis lifts, not algebra inverses.
\end{proof}

[Lemma7.2 and proof, p.8](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The reviewed TeX and PDF agree on Lemma 7.2, p. 8. The supplied defect report dismisses the suspected missing factor and records no correction to this statement. The article GitHub view returned HTTP 503, and the raw GitHub PDF matched the reviewed local copy. The owner clarification in input.request confirms the original complex specializations including q = ±1, the indeterminate over ℂ, and the displayed coefficient without a spectator dimension factor. The strand counts are r = N + 1 with N ≥ 2 and s = m − r, including s = 0. The standard adjacent-block inclusion and parabolic minima give the sum over dJ with the positive basis lift of d⁻¹. Schur elements are the reciprocals of the canonical trace values on rank-one block idempotents, and the restricted ranks of those idempotents give the multiplicities. The exact type elaborated through the shared slot at the assigned Lean 4.37.0-rc1 kernel pin. The adjacent-block inclusion and positive-basis norm also elaborated at Lean 4.36.0-rc2 through that slot. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=8 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem RelativeNormCharacterFormula : let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N) (s : Nat),
    let r := N + 1
    let m := r + s
    let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
    let B := TensorProduct K (H r) (H s)
    let inclusion : B →ₐ[K] H m :=
      Algebra.TensorProduct.lift
        (TauCeti.TypeAHeckeAlgebra.castAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.natAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.commute_castAdd_natAdd (R := K) (q := q))
    let cs := TauCeti.permCoxeterSystem m
    let minimum := CoxeterSystem.IsMinimalCosetRep cs (TauCeti.blockParabolicSet r s)
    letI : DecidablePred minimum := Classical.decPred minimum
    let D := Finset.filter minimum (Finset.univ : Finset (Equiv.Perm (Fin m)))
    let Tw : Equiv.Perm (Fin m) → H m := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let Tableau := fun (n : Nat) (lam : Nat.Partition n) =>
      TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)
    let row := fun (n : Nat) (lam : Nat.Partition n) =>
      TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
    let split := fun n : Nat =>
      TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
        (fun d hd _ => regular d hd)
    let block := fun (n : Nat) (lam : Nat.Partition n) =>
      LinearMap.comp (LinearMap.proj lam) (AlgEquiv.toLinearMap (split n))
    let τ := fun n : Nat =>
      TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
    let τB : B →ₗ[K] K :=
      LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid K K))
        (TensorProduct.map (τ r) (τ s))
    let primitive := fun (n : Nat) (lam : Nat.Partition n) =>
      (AlgEquiv.symm (split n)) (Pi.single lam (Matrix.single (row n lam) (row n lam) (1 : K)))
    let labels := Nat.Partition r × Nat.Partition s
    let primitiveB := fun μ : labels =>
      TensorProduct.tmul K (primitive r μ.1) (primitive s μ.2)
    let blockB := fun μ : labels =>
      LinearMap.comp
        (TensorProduct.lift (Matrix.kroneckerBilinear (R := K) (α := K)))
        (TensorProduct.map (block r μ.1) (block s μ.2))
    let sH := fun lam : Nat.Partition m => (τ m (primitive m lam))⁻¹
    let sB := fun μ : labels => (τB (primitiveB μ))⁻¹
    let multiplicity := fun (lam : Nat.Partition m) (μ : labels) =>
      Module.finrank K
        (LinearMap.range (Matrix.toLin' (block m lam (inclusion (primitiveB μ)))))
    ∀ (c : Subalgebra.center K B) (lam : Nat.Partition m),
      let cScalar := fun μ : labels =>
        let t := (row r μ.1, row s μ.2)
        blockB μ c.val t t
      let norm := Finset.sum D (fun d => Tw d * inclusion c.val * Tw (d⁻¹))
      block m lam norm =
        (sH lam * Finset.sum Finset.univ (fun μ : labels =>
          (multiplicity lam μ : K) * cScalar μ / sB μ)) •
          (1 : Matrix (Tableau m lam) (Tableau m lam) K)
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 q.ne_zero) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
```

Immediate internal dependencies: MatrixUnitHigmanTrace, HeckeCanonicalTraceDuality, ParabolicLengthAdditiveDecomposition, SplitSymmetricTraceWeights.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiKernel_canonicalTrace_Tw_mul_Tw, TauCetiKernel_canonicalTrace_mul_comm, TauCetiKernel_forall_canonicalTrace_mul_eq_zero_iff, TauCetiKernel_castAdd_T, TauCetiKernel_natAdd_T, TauCetiKernel_finSumPerm_transposition_one, TauCetiKernel_finSumPerm_one_transposition, TauCetiKernel_permCoxeterSystem_length_finSumPerm, TauCetiKernel_Tw_wordProd, TauCetiKernel_Tw_mul_Tw, TauCetiKernel_finSumPermHom_injective, TauCetiKernel_seminormalPiEquiv, TauCetiKernel_ParabolicBlockSubgroup, TauCetiKernel_ParabolicRightFactorization, TauCetiKernel_ParabolicRightLength, MathlibKernel_TensorProductPiRight, MathlibKernel_MatrixKroneckerAlgEquiv, MathlibKernel_ProjectionTrace (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RelativeNormCharacterFormula.json), [proof](FusedCentrality/RelativeNormCharacterFormula.lean), [compilation evidence](evidence/RelativeNormCharacterFormula-compile.json).

## SignSchurNormalization: Sign Schur normalization and the relative-norm spectrum

Main result; compiled and axiom-checked.

### Article

In this section $K$ and the parameters are as in
Theorem~\ref{thm:kernel}. The ordinary Hecke algebras and their Young
parabolic subalgebras are split semisimple in this range
\cite[\S\S3.1,4.2]{CP}. Their simple modules are the seminormal
modules $V_\lambda$ indexed by partitions; $\ell(\lambda)$ denotes the number of nonzero rows. We use only the elementary
restriction calculation below, not a conjectural generator theorem.

Let $\varepsilon=(1^r)$ denote the sign-labelled $\HH_r$-module,
on which each $T_i$ acts as $-q^{-1}$.
The two eigenrelations for $a_r$ show that it vanishes on every
other simple $\HH_r$-module: any nonzero image would give a
one-dimensional sign submodule. Consequently
$a_r=p_rz_\varepsilon$, where
$p_r=\sum_{w\in\Sym_r}q^{-2\ell(w)}$.
Since $\tau_r(a_r)=1$ and $\dim V_\varepsilon=1$, one has
$p_r=s_\varepsilon$. The product trace on $B$ has Schur elements
$s^B_{(\alpha,\nu)}=s_\alpha s_\nu$. Thus the sign factor cancels
in Lemma~\ref{lem:norm-character}, giving
\begin{equation}\label{eq:norm-spectrum}
 Z|_{V_\lambda}
   =s_\lambda\sum_{\nu\vdash m-r}
       \frac{m_{\lambda;(\varepsilon,\nu)}}{s_\nu}\Id.
\end{equation}

[Section7.2, unnumbered sign normalization and Eq.(12), pp.8–9](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The reviewed TeX and PDF agree in §7.2, pp. 8–9, on the sign normalization, the product-trace Schur factors and Eq. (12). The supplied defect report was accessible and its raw copy matched the local report. It confirms the coefficient as printed. Owner clarification article-extension-ee94a607e80c7753 selects the combined manuscript and retains N ≥ 2 and all original parameters, including q = ±1 and the rational-function indeterminate. The formula uses r = N + 1 and m = r + s, including the empty spectator at s = 0. The sum uses the minimum of each coset dJ and the positive basis lift of d⁻¹. Schur elements are reciprocal trace values on rank-one block idempotents. The ranks of the included idempotents on each ambient block give the restriction multiplicities in Eq. (12). The type elaborated on the assigned Lean 4.37.0-rc1 pin, and the relative-norm expression elaborated separately on Lean 4.36.0-rc2. Both checks used the shared slot. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=8 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem SignSchurNormalization : let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N) (s : Nat),
    let r := N + 1
    let m := r + s
    let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
    let B := TensorProduct K (H r) (H s)
    let inclusion : B →ₐ[K] H m :=
      Algebra.TensorProduct.lift
        (TauCeti.TypeAHeckeAlgebra.castAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.natAdd K q r s)
        (TauCeti.TypeAHeckeAlgebra.commute_castAdd_natAdd (R := K) (q := q))
    let Tableau := fun (n : Nat) (lam : Nat.Partition n) =>
      TauCeti.StandardYoungTableau (YoungDiagram.ofPartition lam)
    let row := fun (n : Nat) (lam : Nat.Partition n) =>
      TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
    let split := fun n : Nat =>
      TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
        (fun d hd _ => regular d hd)
    let block := fun (n : Nat) (lam : Nat.Partition n) =>
      LinearMap.comp (LinearMap.proj lam) (AlgEquiv.toLinearMap (split n))
    let trace := fun n : Nat =>
      TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
    let traceB : B →ₗ[K] K :=
      LinearMap.comp (LinearEquiv.toLinearMap (TensorProduct.lid K K))
        (TensorProduct.map (trace r) (trace s))
    let primitive := fun (n : Nat) (lam : Nat.Partition n) =>
      (AlgEquiv.symm (split n)) (Pi.single lam (Matrix.single (row n lam) (row n lam) (1 : K)))
    let primitiveB := fun (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
      TensorProduct.tmul K (primitive r alpha) (primitive s nu)
    let schur := fun (n : Nat) (lam : Nat.Partition n) => (trace n (primitive n lam))⁻¹
    let schurB := fun (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
      (traceB (primitiveB alpha nu))⁻¹
    let epsilon := TauCeti.Nat.Partition.ones r
    let zSign : H r :=
      (AlgEquiv.symm (split r)) (Pi.single epsilon (1 : Matrix (Tableau r epsilon) (Tableau r epsilon) K))
    let signScalar : K := -((q⁻¹ : Units K) : K)
    let csR := TauCeti.permCoxeterSystem r
    let aR : H r := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
      (fun w => signScalar ^ CoxeterSystem.length csR w • TauCeti.TypeAHeckeAlgebra.Tw q csR w)
    let pR : K := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
      (fun w => ((q⁻¹ : Units K) : K) ^ (2 * CoxeterSystem.length csR w))
    let cs := TauCeti.permCoxeterSystem m
    let prefixIndices : Set (Fin (m - 1)) :=
      {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
    let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs prefixIndices signScalar
    let minimum := CoxeterSystem.IsMinimalCosetRep cs (TauCeti.blockParabolicSet r s)
    letI : DecidablePred minimum := Classical.decPred minimum
    let D := Finset.filter minimum (Finset.univ : Finset (Equiv.Perm (Fin m)))
    let Tw : Equiv.Perm (Fin m) → H m := TauCeti.TypeAHeckeAlgebra.Tw q cs
    let Z := Finset.sum D (fun d => Tw d * a * Tw (d⁻¹))
    let multiplicity := fun (lam : Nat.Partition m) (alpha : Nat.Partition r) (nu : Nat.Partition s) =>
      Module.finrank K
        (LinearMap.range (Matrix.toLin' (block m lam (inclusion (primitiveB alpha nu)))))
    (∀ i : Fin (r - 1),
      block r epsilon (TauCeti.TypeAHeckeAlgebra.T q i) =
        signScalar • (1 : Matrix (Tableau r epsilon) (Tableau r epsilon) K)) ∧
    aR = pR • zSign ∧
    pR = schur r epsilon ∧
    (∀ (alpha : Nat.Partition r) (nu : Nat.Partition s),
      schurB alpha nu = schur r alpha * schur s nu) ∧
    (∀ lam : Nat.Partition m,
      block m lam Z =
        (schur m lam * Finset.sum Finset.univ (fun nu : Nat.Partition s =>
          (multiplicity lam epsilon nu : K) / schur s nu)) •
          (1 : Matrix (Tableau m lam) (Tableau m lam) K))
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
```

Immediate internal dependencies: RelativeNormCharacterFormula, ParabolicAntisymmetrizer, SplitSymmetricTraceWeights.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiKernelOnesRowLength, TauCetiKernelSignTableauSingleton, TauCetiKernelSignAxialDistance, TauCetiKernelSignBlockSeminormal, TauCetiKernelSignSeminormalScalar, TauCetiKernelSignSeminormalGenerator, TauCetiKernelSignGeneratorCast, TauCetiKernelSignGeneratorAdjoin, TauCetiKernel_canonicalTrace_Tw, TauCetiKernel_canonicalTrace_mul_comm, TauCetiKernel_forall_canonicalTrace_mul_eq_zero_iff, TauCetiKernel_Tw_wordProd, TauCetiKernel_castAdd_T, TauCetiKernelPrefixParabolicRange, TauCetiKernelPrefixRestrictedWord, TauCetiKernelSignWeightedBasisSum, TauCetiKernelSignFullParabolicSum, TauCetiKernelSignParameterRegularity (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SignSchurNormalization.json), [proof](FusedCentrality/SignSchurNormalization.lean), [compilation evidence](evidence/SignSchurNormalization-compile.json).

## FirstColumnSignRestriction: First-column sign restriction and multiplicity one

Main result; compiled and axiom-checked.

### Article

Let $r=N+1\ge2$ and let $\mathbf k=(k_1,\ldots,k_r)$ be positive integers.
Put $m=\sum_i k_i$, $b_i=\sum_{j<i}k_j$, and
$B_i=\{b_i+1,\ldots,b_i+k_i\}$. The Young parabolic subgroup is
$P=\prod_i\Sym(B_i)\le W=\Sym_m$. Products of permutations act from
right to left. Their Coxeter length $\ell(w)$ is the number of inversions.

For the original kernel question take $N\ge2$, as in \cite[\S5]{CP}, and work over
$K=\C(q)$ with $q$ indeterminate, or over $K=\C$ with $q\ne0$
and $q^2$ not a nontrivial root of unity; the specializations $q=\pm1$
are included.

In this section $K$ and the parameters are as in
Theorem~\ref{thm:kernel}. The ordinary Hecke algebras and their Young
parabolic subalgebras are split semisimple in this range
\cite[\S\S3.1,4.2]{CP}. Their simple modules are the seminormal
modules $V_\lambda$ indexed by partitions; $\ell(\lambda)$ denotes the number of nonzero rows. We use only the elementary
restriction calculation below, not a conjectural generator theorem.

\begin{lemma}[First-column restriction]\label{lem:first-column}
If $\ell(\lambda)<r$, no $V_\varepsilon\otimes V_\nu$ occurs in
$V_\lambda|_B$. If $\ell(\lambda)=r$, its entire sign-isotypic part is
\[
 z_\varepsilon V_\lambda
  \cong V_\varepsilon\otimes V_{\lambda-(1^r)},
\]
with multiplicity one.
\end{lemma}
\begin{proof}
In the seminormal standard-tableau basis, the boxes containing
$1,\ldots,r$ form a Young subdiagram $\alpha\subseteq\lambda$.
Fixing all positions of the later labels gives an $\HH_r$-stable
subspace isomorphic to $V_\alpha$; its generator matrices are exactly
the matrices on the prefix tableau. Partitioning the basis in this
way is an actual direct sum. Only $\alpha=(1^r)$ carries the sign
character, by the irreducible classification. Equivalently, the
sign-isotypic part is precisely the span of tableaux whose first
$r$ entries fill the first column.
If $\lambda$ has fewer than $r$ rows there are no such tableaux.
If it has exactly $r$ rows, deleting that column and translating the
remaining boxes one place left produces the ordinary partition
$\nu=\lambda-(1^r)$. Translation preserves all axial content differences.
Hence the spectator generators $T_{r+1},\ldots,T_{m-1}$ have precisely
the matrices of $V_\nu$ on the remaining standard tableaux, with labels
shifted by $r$. This is the intertwiner, and proves multiplicity one.
These are direct instances of \cite[(15)--(16), (31)--(32)]{CP}.
Formula (16) also has the stated $q^2=1$ specializations, so the proof
holds at $q=\pm1$ as well as at all other original parameters.
When $m=r$, the spectator is $\HH_0=K$ and $\nu=\varnothing$;
its dimension and Schur element are both $1$.
\end{proof}

Source scope clarification after Theorem1.2: The proof at n=r does not require the block sizes to be ordered.

[Lemma7.3 and proof, p.9](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=9)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Lemma 7.3 on page 9 agrees in the reviewed local TeX and PDF. The supplied defect-report page returned HTTP 503. Its raw GitHub copy matched the local report and records no statement correction for this lemma. The current owner clarification in input.request, recorded in article-extension-ee94a607e80c7753, selects the kernel manuscript and the pinned Lean 4.37.0-rc1 workspace. The type keeps N ≥ 2 and arbitrary positive base-level block sizes. It covers the actual rational-function indeterminate and all admitted complex units, including q = ±1. The sign-isotypic part is the image of the normalized prefix antisymmetrizer. The isomorphism covers that entire image and intertwines the actual prefix and shifted spectator generators, expressing one copy of the sign tensor the column-deleted seminormal module. When m = r the spectator diagram is empty and the generator conditions give the scalar H₀ case. The shared-slot check elaborated the proposition with the checked ParabolicAntisymmetrizer import and recorded only standard axioms. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=9 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md https://raw.githubusercontent.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/main/docs/kernel-generation/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem FirstColumnSignRestriction : let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      ∀ (shape : YoungDiagram) (hsize : shape.card = m),
        let V := TauCeti.StandardYoungTableau shape → K
        let ρ := TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
          (fun d hd _ => regular d hd)
        let prefixIndices : Set (Fin (shape.card - 1)) :=
          {i | Fin.val i + 1 < r}
        let signScalar : K := -((q⁻¹ : Units K) : K)
        let a := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q)
          (TauCeti.permCoxeterSystem shape.card) prefixIndices signScalar
        let p := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin r)))
          (fun w => ((q⁻¹ : Units K) : K) ^ (2 * (TauCeti.permCoxeterSystem r).length w))
        let signPart : Submodule K V := LinearMap.range (ρ (p⁻¹ • a))
        (shape.colLen 0 < r → signPart = ⊥) ∧
        (shape.colLen 0 = r →
          ∃ (ν : YoungDiagram) (hν : ν.card = m - r),
            (∀ row : Nat, ν.rowLen row = shape.rowLen row - 1) ∧
            let U := TauCeti.StandardYoungTableau ν → K
            let σ := TauCeti.TypeAHeckeAlgebra.seminormalRep q ν
              (fun d hd _ => regular d hd)
            ∃ f : U ≃ₗ[K] signPart,
              let includeSign : U → V := fun u => (f u : V)
              (∀ (i : Fin (shape.card - 1)) (_ : i ∈ prefixIndices) (u : U),
                ρ (TauCeti.TypeAHeckeAlgebra.T q i) (includeSign u) =
                  signScalar • includeSign u) ∧
              (∀ (j : Fin (ν.card - 1)) (u : U),
                ρ (TauCeti.TypeAHeckeAlgebra.T q
                  (⟨r + Fin.val j, by
                    have hj := j.isLt
                    omega⟩ : Fin (shape.card - 1))) (includeSign u) =
                  includeSign (σ (TauCeti.TypeAHeckeAlgebra.T q j) u)))
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 q.ne_zero) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
```

Immediate internal dependencies: ParabolicAntisymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiKernelPrefixParabolicRange, TauCetiKernelPrefixReducedWords, TauCetiKernelPrefixHeckeWord, TauCetiKernelPrefixEigenSum, TauCetiKernelSignPoincare, TauCetiKernelAdditiveMurphyRecursion, TauCetiKernelAdditiveContent, TauCetiKernelSeminormalMurphy, TauCetiKernelSeminormalGenerators, TauCetiKernelTableauContentSwap, TauCetiKernelColumnExtendByZero (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FirstColumnSignRestriction.json), [proof](FusedCentrality/FirstColumnSignRestriction.lean), [compilation evidence](evidence/FirstColumnSignRestriction-compile.json).

## MinimalKernelSpectrum: Nonzero fused antisymmetrizer scalar on every minimal kernel block

Main result; compiled and axiom-checked.

### Article

Let $r=N+1\ge2$ and let $\mathbf k=(k_1,\ldots,k_r)$ be positive integers.
Put $m=\sum_i k_i$, $b_i=\sum_{j<i}k_j$, and
$B_i=\{b_i+1,\ldots,b_i+k_i\}$. The Young parabolic subgroup is
$P=\prod_i\Sym(B_i)\le W=\Sym_m$. Products of permutations act from
right to left. Their Coxeter length $\ell(w)$ is the number of inversions.

For the original kernel question take $N\ge2$, as in \cite[\S5]{CP}, and work over
$K=\C(q)$ with $q$ indeterminate, or over $K=\C$ with $q\ne0$
and $q^2$ not a nontrivial root of unity; the specializations $q=\pm1$
are included.

In this section $K$ and the parameters are as in
Theorem~\ref{thm:kernel}. The ordinary Hecke algebras and their Young
parabolic subalgebras are split semisimple in this range
\cite[\S\S3.1,4.2]{CP}. Their simple modules are the seminormal
modules $V_\lambda$ indexed by partitions; $\ell(\lambda)$ denotes the number of nonzero rows. We use only the elementary
restriction calculation below, not a conjectural generator theorem.

\begin{proposition}[Nonzero scalar on every minimal-level kernel block]
\label{prop:kernel-spectrum}
For every nonzero corner module $W_{\mathbf k,\lambda}=eV_\lambda$
at $r=N+1$ blocks, $\ell(\lambda)\le r$, and
\[
 X|_{W_{\mathbf k,\lambda}}=
 \begin{cases}
 0,&\ell(\lambda)<r,\\[2pt]
 \displaystyle\frac{s_\lambda}{\beta s_{\lambda-(1^r)}}\Id,
     &\ell(\lambda)=r.
 \end{cases}
\]
The scalar in the second line is nonzero for every original parameter.
\end{proposition}
\begin{proof}
The nonzero corner labels are the partitions dominating
$\operatorname{sort}(k_1,\ldots,k_r)$
\cite[Theorem 6.5(2)]{CP}. Summing dominance through row $r$ forces
all later rows to be zero. Apply Lemma~\ref{lem:first-column} to
\eqref{eq:norm-spectrum}. There is no contribution when the length
is smaller than $r$, and precisely the single constituent
$\nu=\lambda-(1^r)$ when its length is $r$.
Proposition~\ref{prop:compression} gives $eZe=\beta X$.
On $eV_\lambda$, compression preserves the ambient scalar, so the
claimed formula follows. Both Schur elements are nonzero by the
nondegenerate trace and split semisimplicity. Also
$\beta=\prod_i\br{k_i}$ is a unit. This proves nonvanishing directly,
without inferring anything about specializations from a generic value.
\end{proof}

Source scope clarification after Theorem1.2: The proof at n=r does not require the block sizes to be ordered.

[Proposition7.4 and proof, p.9](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=9)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Proposition 7.4 on page 9 agrees in the reviewed TeX and PDF. The supplied defect report was accessible, and its raw copy matches the local report. It records no statement correction for Proposition 7.4. Owner clarification article-extension-ee94a607e80c7753 selects the combined manuscript and the Lean 4.37.0-rc1 kernel workspace. The type retains N ≥ 2, arbitrary positive base-level block sizes, every admitted complex unit including q = ±1, and the actual rational-function indeterminate. The scalar identities use the inclusion of the image of the block symmetrizer into the actual seminormal module. Schur elements are reciprocals of canonical trace values on rank-one block idempotents. The row lengths specify the column-deleted partition, including the empty partition when m = r. The shared-slot check elaborated the Lean 4.37 statement, and a separate Lean 4.36 check verified the existing compression type. Both audits reported only standard axioms. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=9 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem MinimalKernelSpectrum : let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (_ : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (_ : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
      let cs := TauCeti.permCoxeterSystem m
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun n => ((q : K) ^ 2) ^ n)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      let hQP : IsUnit QP := by
        apply isUnit_iff_ne_zero.mpr
        dsimp only [QP]
        refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
        simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
          regular (j + 1) (Nat.succ_pos j)
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H m := (↑((IsUnit.unit hQP)⁻¹) : K) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
            TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
      let prefixIndices : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units (H m) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H m := e * (↑Gamma : H m) * a * (↑(Gamma⁻¹) : H m) * e
      let beta := Finset.prod Finset.univ (fun i : Fin r => qInteger (k i))
      let schur := fun (n : Nat) (lam : Nat.Partition n) =>
        let split := TauCeti.TypeAHeckeAlgebra.seminormalPiEquiv (n := n) (q := q)
          (fun d hd _ => regular d hd)
        let t := TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition lam)
        let primitive := (AlgEquiv.symm split) (Pi.single lam (Matrix.single t t (1 : K)))
        (TauCeti.TypeAHeckeAlgebra.canonicalTrace (q := q) (TauCeti.permCoxeterSystem n)
          primitive)⁻¹
      ∀ lam : Nat.Partition m,
        let shape := YoungDiagram.ofPartition lam
        let V := TauCeti.StandardYoungTableau shape → K
        let cast : H m ≃ₐ[K] H shape.card :=
          AlgEquiv.cast (A := H) (Eq.symm (YoungDiagram.card_ofPartition lam))
        let ρ : H m →ₐ[K] Module.End K V :=
          AlgHom.comp (TauCeti.TypeAHeckeAlgebra.seminormalRep q shape
            (fun d hd _ => regular d hd)) (AlgEquiv.toAlgHom cast)
        let corner : Submodule K V := LinearMap.range (ρ e)
        corner ≠ ⊥ →
          shape.colLen 0 ≤ r ∧
          (shape.colLen 0 < r → ∀ v : ↥corner, ρ X (v : V) = 0) ∧
          (shape.colLen 0 = r →
            ∃ nu : Nat.Partition (m - r),
              (∀ row : Nat, (YoungDiagram.ofPartition nu).rowLen row = shape.rowLen row - 1) ∧
              let scalar := schur m lam / (beta * schur (m - r) nu)
              scalar ≠ 0 ∧ ∀ v : ↥corner, ρ X (v : V) = scalar • (v : V))
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
```

Immediate internal dependencies: FirstColumnSignRestriction, SignSchurNormalization, ExactParabolicCompression, SplitSymmetricTraceWeights, ParabolicSymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiKernelWordCosetBasis, TauCetiKernelWordCosetDecomposition, TauCetiKernelWordJimboT, TauCetiKernelWordJimboBasisCases, TauCetiKernelRightSignEigenrelation, TauCetiKernelColumnSuperstandardReading, TauCetiKernelShiftedTailGenerator, TauCetiKernelSignBlockSeminormal, TauCetiKernelPrefixEigenSum (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/MinimalKernelSpectrum.json), [proof](FusedCentrality/MinimalKernelSpectrum.lean), [compilation evidence](evidence/MinimalKernelSpectrum-compile.json).

## MinimalKernelGeneration: Kernel generation on the first N+1 blocks

Main result; compiled and axiom-checked.

### Article

Let $r=N+1\ge2$ and let $\mathbf k=(k_1,\ldots,k_r)$ be positive integers.
Put $m=\sum_i k_i$, $b_i=\sum_{j<i}k_j$, and
$B_i=\{b_i+1,\ldots,b_i+k_i\}$. The Young parabolic subgroup is
$P=\prod_i\Sym(B_i)\le W=\Sym_m$. Products of permutations act from
right to left. Their Coxeter length $\ell(w)$ is the number of inversions.

For the original kernel question take $N\ge2$, as in \cite[\S5]{CP}, and work over
$K=\C(q)$ with $q$ indeterminate, or over $K=\C$ with $q\ne0$
and $q^2$ not a nontrivial root of unity; the specializations $q=\pm1$
are included.

\begin{theorem}[Generation at the first failure level]\label{thm:base-kernel}
For arbitrary positive block sizes on $r=N+1$ blocks,
\[
 A_r X A_r=\ker\rho_{N,r}.
\]
\end{theorem}
\begin{proof}
The semisimple corner decomposes as
$A_r\cong\bigoplus_{\lambda:eV_\lambda\ne0}\End_K(eV_\lambda)$.
Its Schur--Weyl kernel is exactly the sum of blocks with
$\ell(\lambda)>N$ \cite[Theorem 8.3(1)]{CP}.
Since all corner labels have length at most $r=N+1$, those blocks
are exactly the ones of length $r$.
Proposition~\ref{prop:kernel-spectrum} says that $X$ is zero on all
other blocks and a nonzero scalar on each of these blocks.
Multiply $X$ by the central identity of a chosen block and by the
inverse scalar to obtain that block identity. It generates the entire
matrix block as a two-sided ideal. Hence $X$ generates exactly the
whole kernel.
\end{proof}

Source scope clarification after Theorem1.2: The proof at n=r does not require the block sizes to be ordered.

[Theorem7.5 and proof, pp.9–10](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=9)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Theorem 7.5 on page 9 agrees in the reviewed TeX and PDF. The defect report was accessible and its raw copy matched the local report. It records no statement correction for Theorem 7.5. Owner clarification article-extension-ee94a607e80c7753 selects the combined manuscript and the Lean 4.37.0-rc1 kernel workspace. The type keeps N ≥ 2 and arbitrary positive block sizes at r = N + 1. It covers all admitted complex units, including q = ±1, and the actual rational-function indeterminate over Complex. The parameter cases establish the quantum-factorial invertibility needed to construct the block idempotent. The two-sided ideal is generated by the concrete sandwich in the Hecke corner using the algebra inverse of the positive braid lift. The tensor action is transported from Jimbo by pointwise Fin.rev on words and the canonical tensor-basis equivalence, with q fixed. Its restriction to the image of the block idempotent supplies the kernel on the right. The statement elaborated and passed the standard-axiom audit in the assigned Lean 4.37.0-rc1 workspace. The registered idempotence supplier passed a separate Lean 4.36.0-rc2 check. Both checks used the shared compilation slot. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=9 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem MinimalKernelGeneration : let cornerAction :=
  fun (K H U : Type) [Field K] [Ring H] [Algebra K H] [AddCommGroup U] [Module K U]
      (π : H →ₐ[K] Module.End K U) (e : H) (he : IsIdempotentElem e) =>
    let A := IsIdempotentElem.Corner he
    let V := LinearMap.range (π e)
    show A →+* Module.End K ↥V from by
      let preserves (x : A) : ∀ v ∈ V, π (Subtype.val x) v ∈ V := by
        intro v _
        have hx := ((Subsemigroup.mem_corner_iff he).mp (Subtype.property x)).1
        refine ⟨π (Subtype.val x) v, ?_⟩
        change π e (π (Subtype.val x) v) = _
        rw [← mul_apply_eq_comp, ← map_mul, hx]
      let act (x : A) : Module.End K ↥V :=
        LinearMap.restrict (π (Subtype.val x)) (preserves x)
      refine { toFun := act, map_zero' := ?zero, map_one' := ?one,
               map_add' := ?add, map_mul' := ?mul }
      case zero =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π 0 (Subtype.val v) = 0
        simp only [map_zero, LinearMap.zero_apply]
      case one =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π e (Subtype.val v) = Subtype.val v
        obtain ⟨w, hw⟩ := (LinearMap.mem_range.mp (Subtype.property v))
        rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
      case add =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x + Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (Subtype.val v) + π (Subtype.val y) (Subtype.val v)
        simp only [map_add, LinearMap.add_apply]
      case mul =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x * Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (π (Subtype.val y) (Subtype.val v))
        rw [map_mul, mul_apply_eq_comp]
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  ∀ (N : Nat) (hN : 2 ≤ N),
    let r := N + 1
    ∀ (k : Fin r → Nat) (hk : ∀ i : Fin r, 0 < k i),
      let m := Finset.sum Finset.univ k
      let H := fun n : Nat => TauCeti.TypeAHeckeAlgebra K q n
      let cs := TauCeti.permCoxeterSystem m
      let qInteger := fun j : Nat =>
        Finset.sum (Finset.range j) (fun n => ((q : K) ^ 2) ^ n)
      let QP := Finset.prod Finset.univ (fun i : Fin r =>
        Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
      let hQP : IsUnit QP := by
        apply isUnit_iff_ne_zero.mpr
        dsimp only [QP]
        refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
        simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
          regular (j + 1) (Nat.succ_pos j)
      let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
      let P := TauCeti.fiberSubgroup (fun x : Fin m => (coordinates x).1)
      letI : Fintype ↥P := Fintype.ofFinite ↥P
      let e : H m := (↑((IsUnit.unit hQP)⁻¹) : K) •
        Finset.sum Finset.univ (fun p : ↥P =>
          (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
            TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
      let prefixIndices : Set (Fin (m - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H m := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) k
      let word : List (Fin (m - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m - 1)))) (List.finRange r)
      let Gamma : Units (H m) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let he : IsIdempotentElem e := by
        obtain ⟨he, _⟩ :=
          (ParabolicSymmetrizer K q N (Nat.le_trans hN (Nat.le_succ N)) k hk hQP).2.2
        exact he
      let A := IsIdempotentElem.Corner he
      let middle : H m := (↑Gamma : H m) * a * (↑(Gamma⁻¹) : H m)
      let X : A := ⟨e * middle * e, ⟨middle, rfl⟩⟩
      let U := PiTensorProduct K (fun _ : Fin m => Finsupp (Fin N) K)
      let tensorBasis : U ≃ₗ[K] Finsupp (Fin m → Fin N) K := by
        classical
        exact PiTensorProduct.ofFinsuppEquiv'
      let colourRev : Equiv.Perm (Fin m → Fin N) :=
        Equiv.piCongrRight (fun _ : Fin m => (Fin.revPerm : Equiv.Perm (Fin N)))
      let reverseWords : Finsupp (Fin m → Fin N) K ≃ₗ[K] Finsupp (Fin m → Fin N) K :=
        Finsupp.domLCongr colourRev
      let wordToTensor := LinearEquiv.trans reverseWords (LinearEquiv.symm tensorBasis)
      let π : H m →ₐ[K] Module.End K U :=
        AlgHom.comp (AlgEquiv.toAlgHom (LinearEquiv.conjAlgEquiv K wordToTensor))
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q (n := m))
      let ρ := cornerAction K (H m) U π e he
      TwoSidedIdeal.span ({X} : Set A) = TwoSidedIdeal.ker ρ
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
```

Immediate internal dependencies: MinimalKernelSpectrum, ParabolicSymmetrizer.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiKernelSignBlockSeminormal, TauCetiKernelSignSeminormalGenerator, TauCetiKernel_Tw_wordProd, TauCetiKernelWordJimboT, TauCetiKernelWordJimboBasisCases, TauCetiKernelRowSuperstandardReading, MathlibKernelTensorWordBasis, MathlibKernelMatrixUnitExtraction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/MinimalKernelGeneration.json), [proof](FusedCentrality/MinimalKernelGeneration.lean), [compilation evidence](evidence/MinimalKernelGeneration-compile.json).

## SortedHorizontalStripPredecessor: A forbidden predecessor survives in the decreasing block tower

Main result; compiled and axiom-checked.

### Article

A predecessor of a visible shape lambda at level n is a partition mu dominating (k_1,...,k_(n-1)) such that lambda/mu is a horizontal strip of k_n boxes.

\begin{lemma}[A forbidden predecessor survives]\label{lem:sorted-predecessor}
Let $n>r$, $k_1\ge\cdots\ge k_n>0$, and let
$\lambda\vdash\sum_{i\le n}k_i$ dominate $(k_1,\ldots,k_n)$.
If $\ell(\lambda)\ge r$, there is a predecessor $\widetilde\mu$
with $\ell(\widetilde\mu)\ge r$.
\end{lemma}
\begin{proof}
Put $c=k_n$ and pad all partitions by zeros. Let $i$ be the last
row with $\lambda_i\ge c$; it exists because $\lambda_1\ge k_1\ge c$.
Define the greedy predecessor (compare \cite[Lemma 6.2]{CP}) by
\[
 \mu_a=\begin{cases}
 \lambda_a,&a<i,\\
 \lambda_i-c+\lambda_{i+1},&a=i,\\
 \lambda_{a+1},&a>i.
 \end{cases}
\]
The interlacing inequalities $\lambda_a\ge\mu_a\ge\lambda_{a+1}$
show that $\mu$ is a partition and $\lambda/\mu$ is a horizontal strip
of $c$ boxes. Its prefix sums are $\sum_{b\le a}\lambda_b$ for $a<i$
and $\sum_{b\le a+1}\lambda_b-c$ for $a\ge i$.
For $a<i$ dominance follows from that of $\lambda$.
For $i\le a\le n-1$ it follows from
$\sum_{b\le a+1}\lambda_b-c\ge
 \sum_{b\le a+1}k_b-c\ge\sum_{b\le a}k_b$.
For later prefixes both sides equal the total size
$\sum_{b<n}k_b$. Thus $\mu$ is a visible predecessor.
Here and below dominance means all prefix-sum inequalities.
A horizontal strip removes at most one entire row, since two removed
rows would have two removed boxes in column $1$.
Thus if $\ell(\lambda)>r$, every predecessor has at least $r$ rows.
If $\ell(\lambda)=r$ and $\ell(\mu)=r$, use $\mu$ itself.
It remains to treat $\ell(\lambda)=r$ and $\ell(\mu)=r-1$.

Write $\Delta_a=\sum_{b\le a}(\lambda_b-k_b)$ and $\Delta_0=0$.
Dominance gives $\Delta_a\ge0$, and positivity of the remaining parts
with $n>r$ gives $\Delta_r>0$.
Choose $j-1$ to be the last zero among $\Delta_0,\ldots,\Delta_{r-1}$,
and let $j'$ be the last row of the constant plateau beginning at $j$.
Then $\Delta_a>0$ for $j\le a\le r$, and
$\lambda_{j'}=\lambda_j>k_j\ge c$.
If $j'=r$, the greedy last row would remain positive, contrary to
$\ell(\mu)=r-1$. Hence $j'<r$.
The explicit formula gives the crucial bound
\[
 \mu_{j'}\ge\lambda_{j'+1}+1:
\]
if $j'<i$ use $\lambda_{j'}>\lambda_{j'+1}$; if $j'=i$ use
$\lambda_{j'}-c\ge1$.

Move one box from the end of row $j'$ of $\mu$ to a new row $r$.
The bound just proved preserves the partition and the interlacing
$\widetilde\mu_a\ge\lambda_{a+1}$, and its last row has
length $1\le\lambda_r$. Thus $\lambda/\widetilde\mu$ is still a
horizontal strip of size $c$, with $\ell(\widetilde\mu)=r$.
Precisely the prefix sums with $j'\le a<r$ decrease by one.
For those $a$, the first possible greedy prefix has slack $\Delta_a>0$.
The second has slack
$\Delta_{a+1}+k_{a+1}-c>0$, using the decreasing order.
Both are integer slacks of at least one, so the modified prefix still
dominates the required one. All other prefixes are unchanged.
Therefore $\widetilde\mu$ is a visible forbidden predecessor.
\end{proof}

[Lemma7.6 and its corrected proof, p.10](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=10)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. The reviewed TeX and PDF agree on Lemma 7.6 and the definition of a predecessor in §7.3, p. 10. Entries 4 and 5 of the defect report correct intermediate assertions in the proof of CP Theorem 8.3(3). The reviewed manuscript incorporates the proof corrections and retains the statement of Lemma 7.6. The owner direction in input.request selects the combined manuscript and retains its kernel convention r = N + 1 with N ≥ 2. The Lean type uses zero-based indices, all zero-padded prefix sums, first-column lengths for the row counts, and interlacing with the exact skew cardinality for the horizontal strip. The proposition elaborated through the shared slot on Lean 4.36.0-rc2 and on the assigned kernel workspace pins, Lean 4.37.0-rc1. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=10 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem SortedHorizontalStripPredecessor : ∀ (N n : Nat) (_ : 2 ≤ N),
  let r := N + 1
  ∀ (_ : r < n) (k : Fin n → Nat),
    let blockSize := fun i : Nat => if h : i < n then k ⟨i, h⟩ else 0
    let blockPrefix := fun a : Nat => Finset.sum (Finset.range a) blockSize
    let rowPrefix := fun (shape : YoungDiagram) (a : Nat) =>
      Finset.sum (Finset.range a) (YoungDiagram.rowLen shape)
    ∀ (_ : Antitone k) (_ : ∀ i : Fin n, 0 < k i) (lam : YoungDiagram),
      YoungDiagram.card lam = blockPrefix n →
      (∀ a : Nat, blockPrefix a ≤ rowPrefix lam a) →
      r ≤ YoungDiagram.colLen lam 0 →
      ∃ mu : YoungDiagram,
        YoungDiagram.card mu = blockPrefix (n - 1) ∧
        (∀ a : Nat, blockPrefix (Nat.min a (n - 1)) ≤ rowPrefix mu a) ∧
        (∀ i : Nat, YoungDiagram.rowLen lam (i + 1) ≤ YoungDiagram.rowLen mu i ∧
          YoungDiagram.rowLen mu i ≤ YoungDiagram.rowLen lam i) ∧
        Finset.card (YoungDiagram.cells lam \ YoungDiagram.cells mu) = blockSize (n - 1) ∧
        r ≤ YoungDiagram.colLen mu 0
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: KernelMathlibYoungDiagramFromRows, KernelMathlibYoungDiagramRowCardinality (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SortedHorizontalStripPredecessor.json), [proof](FusedCentrality/SortedHorizontalStripPredecessor.lean), [compilation evidence](evidence/SortedHorizontalStripPredecessor-compile.json).

## FullKernelGeneration: Full kernel generation in the original parameter range

Main result; compiled and axiom-checked.

### Article

For the original kernel question take $N\ge2$, as in \cite[\S5]{CP}, and work over
$K=\C(q)$ with $q$ indeterminate, or over $K=\C$ with $q\ne0$
and $q^2$ not a nontrivial root of unity; the specializations $q=\pm1$
are included. Let $n\ge r=N+1$, and let
$k_1\ge\cdots\ge k_n>0$. For $s\le n$ put
$m_s=\sum_{i\le s}k_i$, let $e_s$ be the block symmetrizer for the
first $s$ blocks, and set $A_s=e_s\HH_{m_s}(K,q)e_s$.
The natural tower inclusion is
$x\mapsto x\otimes e_{k_{s+1}}$; denote its iterates by
$\iota_{s,t}:A_s\to A_t$.
Let $\rho_{N,s}$ be the fused tensor action on
$L^N_{(k_1)}\otimes\cdots\otimes L^N_{(k_s)}$, equivalently the
restriction of the usual Hecke tensor action to the image of $e_s$.
Its image is the centralizer denoted $H^N_{\mathbf k,s}(q)$ in
\cite[Theorem 5.1]{CP}.

\begin{theorem}[Full kernel generation]\label{thm:kernel}
Under these original parameter and decreasing-positive-block hypotheses,
for every $n>N$,
\[
 \ker\rho_{N,n}=A_n\,\iota_{r,n}(X)\,A_n,
 \qquad
 A_n/\langle\iota_{r,n}(X)\rangle\cong H^N_{\mathbf k,n}(q).
\]
Here $X=e_r\Gamma a_r\Gamma^{-1}e_r$ is the element defined in
\eqref{eq:X} for the first $r$ blocks. Thus the defining relation
is exactly $AS_{\mathbf k,N+1}(q)=0$ of
\cite[Conjecture 9.2]{CP}.
\end{theorem}
The proof at $n=r$ does not require the block sizes to be ordered.
The decreasing condition is retained for propagation to $n>r$;
we do not replace the original conjecture with an unordered-tower claim.
Theorems~\ref{thm:centrality} and \ref{thm:kernel} have different
coefficient-ring scopes, as stated.

[Theorem1.2, p.2; proof following Lemma7.6, pp.10–11](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Theorem 1.2 on page 2 agrees in the reviewed TeX and PDF. The article and defect report were accessible, and their GitHub copies match the local files. The report gives no statement correction for this theorem. Owner clarification article-extension-ee94a607e80c7753 selects the combined manuscript and the Lean 4.37.0-rc1 kernel workspace for the original Crampé–Poulain d’Andecy Conjecture 9.2. This endpoint retains N ≥ 2, every n > N, and decreasing positive block sizes. The article's unordered base case is the separate MinimalKernelGeneration endpoint. The parameter clauses cover the rational-function indeterminate over Complex and every admitted complex unit, including q = ±1. They discharge the quantum-factorial invertibility used to define the symmetrizers. The generator is the concrete first-N+1-block sandwich using the algebra inverse, placed on the initial strands by the disjoint-block inclusion with the remaining-block symmetrizer. The conclusion identifies that element in the full corner and states both the two-sided ideal equality and the quotient algebra isomorphism induced by the restricted action. The action uses the canonical tensor-basis equivalence and pointwise Fin.rev colour reversal at the same q to implement the owner's CP convention. The type elaborated through the shared compilation slot on the assigned Lean 4.37.0-rc1 pins and its construction used only standard axioms. The registered symmetrizer and fused antisymmetrizer identification also passed separate shared-slot audits on Lean 4.36.0-rc2. https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/english/fused-antisymmetrizer-kernel-and-centrality.pdf#page=2 https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md [Defect report](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/main/docs/kernel-generation/literature-errors.md).

```lean
theorem FullKernelGeneration : let cornerAlgebra := fun (K H : Type) [Field K] [Ring H] [Algebra K H]
    (e : H) (he : IsIdempotentElem e) =>
  let A := IsIdempotentElem.Corner he
  show Algebra K A from by
    let scalar (c : K) : A := ⟨c • e, (Subsemigroup.mem_corner_iff he).2
      ⟨by rw [mul_smul_comm, he.eq], by rw [smul_mul_assoc, he.eq]⟩⟩
    let scalars : K →+* A :=
      { toFun := scalar
        map_zero' := Subtype.ext (zero_smul K e)
        map_one' := Subtype.ext (one_smul K e)
        map_add' := fun c d => Subtype.ext (add_smul c d e)
        map_mul' := fun c d => Subtype.ext (show (c * d) • e = (c • e) * (d • e) from by
          rw [smul_mul_assoc, mul_smul_comm, he.eq, smul_smul]) }
    exact RingHom.toAlgebra' scalars (fun c x => Subtype.ext (by
      change (c • e) * Subtype.val x = Subtype.val x * (c • e)
      obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).1 (Subtype.property x)
      rw [smul_mul_assoc, mul_smul_comm, hl, hr]))
let cornerAction :=
  fun (K H U : Type) [Field K] [Ring H] [Algebra K H] [AddCommGroup U] [Module K U]
      (π : H →ₐ[K] Module.End K U) (e : H) (he : IsIdempotentElem e) =>
    let A := IsIdempotentElem.Corner he
    letI : Algebra K A := cornerAlgebra K H e he
    let V := LinearMap.range (π e)
    show A →ₐ[K] Module.End K ↥V from by
      let preserves (x : A) : ∀ v ∈ V, π (Subtype.val x) v ∈ V := by
        intro v _
        have hx := ((Subsemigroup.mem_corner_iff he).1 (Subtype.property x)).1
        refine ⟨π (Subtype.val x) v, ?_⟩
        change π e (π (Subtype.val x) v) = _
        rw [← mul_apply_eq_comp, ← map_mul, hx]
      let act (x : A) : Module.End K ↥V :=
        LinearMap.restrict (π (Subtype.val x)) (preserves x)
      have fixed (v : ↥V) : π e (Subtype.val v) = Subtype.val v := by
        obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Subtype.property v)
        rw [← hw, ← mul_apply_eq_comp, ← map_mul, he.eq]
      refine { toFun := act, map_zero' := ?zero, map_one' := ?one,
               map_add' := ?add, map_mul' := ?mul, commutes' := ?scalar }
      case zero =>
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π 0 (Subtype.val v) = 0
        simp only [map_zero, LinearMap.zero_apply]
      case one =>
        apply LinearMap.ext
        intro v
        exact Subtype.ext (fixed v)
      case add =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x + Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (Subtype.val v) + π (Subtype.val y) (Subtype.val v)
        simp only [map_add, LinearMap.add_apply]
      case mul =>
        intro x y
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (Subtype.val x * Subtype.val y) (Subtype.val v) =
          π (Subtype.val x) (π (Subtype.val y) (Subtype.val v))
        rw [map_mul, mul_apply_eq_comp]
      case scalar =>
        intro c
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change π (c • e) (Subtype.val v) = c • Subtype.val v
        rw [_root_.map_smul, LinearMap.smul_apply, fixed]
let endpoint := fun (K : Type) [Field K] (q : Units K)
    (regular : ∀ d : Nat, 0 < d →
      TauCeti.TypeAHeckeAlgebra.additiveContent ((q : K) ^ 2) (d : Int) ≠ 0) =>
  let H := fun m : Nat => TauCeti.TypeAHeckeAlgebra K q m
  let m := fun {s : Nat} (k : Fin s → Nat) => Finset.sum Finset.univ k
  let qInteger := fun j : Nat =>
    Finset.sum (Finset.range j) (fun a => ((q : K) ^ 2) ^ a)
  let QP := fun {s : Nat} (k : Fin s → Nat) =>
    Finset.prod Finset.univ (fun i : Fin s =>
      Finset.prod (Finset.range (k i)) (fun j => qInteger (j + 1)))
  let quantumUnit (s : Nat) (k : Fin s → Nat) : IsUnit (QP k) := by
    apply isUnit_iff_ne_zero.mpr
    dsimp only [QP]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))
    simpa only [qInteger, TauCeti.TypeAHeckeAlgebra.additiveContent_natCast] using
      regular (j + 1) (Nat.succ_pos j)
  let e := fun {s : Nat} (k : Fin s → Nat) =>
    let cs := TauCeti.permCoxeterSystem (m k)
    let coordinates := Equiv.symm (_root_.finSigmaFinEquiv (n := k))
    let P := TauCeti.fiberSubgroup (fun x : Fin (m k) => (coordinates x).1)
    letI : Fintype ↥P := Fintype.ofFinite ↥P
    (↑((IsUnit.unit (quantumUnit s k))⁻¹) : K) •
      Finset.sum Finset.univ (fun p : ↥P =>
        (q : K) ^ CoxeterSystem.length cs (Subtype.val p) •
          TauCeti.TypeAHeckeAlgebra.Tw q cs (Subtype.val p))
  let idempotent (s : Nat) (hs : 2 ≤ s) (k : Fin s → Nat) (hk : ∀ i : Fin s, 0 < k i) :
      IsIdempotentElem (e k) := by
    cases s with
    | zero => exact (Nat.not_succ_le_zero 1 hs).elim
    | succ u =>
      obtain ⟨he, _⟩ := (_root_.ParabolicSymmetrizer K q u hs k hk (quantumUnit (u + 1) k)).2.2
      exact he
  let blockInclusion := fun (a b : Nat) (x : H a) (y : H b) =>
    (TauCeti.TypeAHeckeAlgebra.stageEquiv K q (a + b)).symm
      (TauCeti.InfiniteTypeAHeckeAlgebra.blockIncl K q a b
        (TensorProduct.tmul K
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q a x)
          (TauCeti.TypeAHeckeAlgebra.stageEquiv K q b y)))
  ∀ (N : Nat) (hN : 2 ≤ N),
    let r := N + 1
    ∀ (n : Nat) (hn : N < n) (k : Fin n → Nat) (hk : ∀ i : Fin n, 0 < k i),
      Antitone k →
      let d := n - r
      let split : r + d = n := Nat.add_sub_of_le hn
      let blocks := fun i : Fin (r + d) => k (Fin.cast split i)
      let initialBlocks := fun i : Fin r => blocks (Fin.castAdd d i)
      let suffix := fun i : Fin d => blocks (Fin.natAdd r i)
      let strandSplit : m initialBlocks + m suffix = m k := by
        have hcount := Fin.sum_univ_add blocks
        have hcast := Fintype.sum_equiv (Fin.castOrderIso split).toEquiv blocks k (fun _ => rfl)
        exact Eq.trans hcount.symm hcast
      let cs := TauCeti.permCoxeterSystem (m initialBlocks)
      let prefixIndices : Set (Fin (m initialBlocks - 1)) :=
        {i | Fin.val (TauCeti.BraidGroup.strandSucc i) < r}
      let a : H (m initialBlocks) := TauCeti.TypeAHeckeAlgebra.parabolicEigenSum (q := q) cs
        prefixIndices (-((q⁻¹ : Units K) : K))
      let b := fun i : Fin r => Finset.sum (Finset.Iio i) initialBlocks
      let word : List (Fin (m initialBlocks - 1)) :=
        List.flatMap (fun i : Fin r =>
          List.filter (fun j : Fin (m initialBlocks - 1) => decide (i.val ≤ j.val ∧ j.val < b i))
            (List.reverse (List.finRange (m initialBlocks - 1)))) (List.finRange r)
      let Gamma : Units (H (m initialBlocks)) := List.prod (List.map (TauCeti.TypeAHeckeAlgebra.unitT q) word)
      let X : H (m initialBlocks) :=
        e initialBlocks * (↑Gamma : H (m initialBlocks)) * a * (↑(Gamma⁻¹) : H (m initialBlocks)) * e initialBlocks
      let included : H (m k) := AlgEquiv.cast (R := K) (A := H) strandSplit
        (blockInclusion (m initialBlocks) (m suffix) X (e suffix))
      let he := idempotent n (Nat.le_trans hN (Nat.le_of_lt hn)) k hk
      let A := IsIdempotentElem.Corner he
      letI : Algebra K A := cornerAlgebra K (H (m k)) (e k) he
      let U := PiTensorProduct K (fun _ : Fin (m k) => Finsupp (Fin N) K)
      let tensorBasis : U ≃ₗ[K] Finsupp (Fin (m k) → Fin N) K := by
        classical
        exact PiTensorProduct.ofFinsuppEquiv'
      let colourRev : Equiv.Perm (Fin (m k) → Fin N) :=
        Equiv.piCongrRight (fun _ : Fin (m k) => (Fin.revPerm : Equiv.Perm (Fin N)))
      let reverseWords : Finsupp (Fin (m k) → Fin N) K ≃ₗ[K] Finsupp (Fin (m k) → Fin N) K :=
        Finsupp.domLCongr colourRev
      let wordToTensor := LinearEquiv.trans reverseWords (LinearEquiv.symm tensorBasis)
      let π : H (m k) →ₐ[K] Module.End K U :=
        AlgHom.comp (AlgEquiv.toAlgHom (LinearEquiv.conjAlgEquiv K wordToTensor))
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin N) q (n := m k))
      let ρ := cornerAction K (H (m k)) U π (e k) he
      ∃ Xn : A,
        Subtype.val Xn = included ∧
        let J := TwoSidedIdeal.span ({Xn} : Set A)
        TwoSidedIdeal.ker ρ = J ∧
        ∃ f : (TwoSidedIdeal.ringCon J).Quotient ≃ₐ[K] AlgHom.range ρ,
          ∀ x : A, Subtype.val (f (RingCon.mkₐ K (TwoSidedIdeal.ringCon J) x)) = ρ x
(∀ (q : Units Complex)
    (hq : (q : Complex) ^ 2 = 1 ∨
      ∀ d : Nat, 0 < d → ((q : Complex) ^ 2) ^ d ≠ 1),
  endpoint Complex q (by
    intro d hd
    rcases hq with h | h
    · simpa [h, TauCeti.TypeAHeckeAlgebra.additiveContent_one] using
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd) : (d : Complex) ≠ 0)
    · intro hz
      have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
        (pow_ne_zero 2 (Units.ne_zero q)) (d : Int)
      rw [hz, mul_zero, zpow_natCast] at hmul
      exact h d hd (sub_eq_zero.mp hmul.symm))) ∧
endpoint (RatFunc Complex) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (by
  intro d hd hz
  have hpow : ((RatFunc.X : RatFunc Complex) ^ 2) ^ d = 1 := by
    have hmul := TauCeti.TypeAHeckeAlgebra.sub_one_mul_additiveContent
      (pow_ne_zero 2 (RatFunc.X_ne_zero (K := Complex))) (d : Int)
    change TauCeti.TypeAHeckeAlgebra.additiveContent
      ((RatFunc.X : RatFunc Complex) ^ 2) (d : Int) = 0 at hz
    rw [hz, mul_zero, zpow_natCast] at hmul
    exact sub_eq_zero.mp hmul.symm
  rw [← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial Complex) (RatFunc Complex))] at hpow
  have hdeg := congrArg (Polynomial.natDegree : Polynomial Complex → Nat)
    ((RatFunc.algebraMap_injective Complex) hpow)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega)
```

Immediate internal dependencies: MinimalKernelGeneration, SortedHorizontalStripPredecessor, FusedAntisymmetrizerIdentification, ParabolicSymmetrizer, HeckeCanonicalTraceDuality, MinimalKernelSpectrum.

Existing repository dependencies: none.

Immediate external dependencies: TauCetiKernelFiniteStageEmbedding, TauCetiKernelStageBlockPureTensor, TauCetiKernelFiniteBlockTransport, TauCetiKernelOrdinarySeminormalRestriction, TauCetiKernelHorizontalSwapCoefficients, TauCetiKernelParabolicSymmetrizerSquare, TauCetiKernelParabolicReducedWordForProjectors, TauCetiKernel_Tw_wordProd, TauCetiKernel_commute_castAdd_natAdd, TauCetiKernel_seminormalPiEquiv, MathlibKernelMatrixUnitExtraction, MathlibKernelAlgebraQuotientRange, TauCetiKernel_castAdd_T, TauCetiKernelShiftedTailGenerator, TauCetiKernelSignGeneratorAdjoin, TauCetiKernelFixedTailGeneratorAction, TauCetiKernelFixedTailDistances, TauCetiKernelFixedTailRowOrder, MathlibKernelFixedTailFiniteOrder, TauCetiKernelFiberSubgroupMembership, TauCetiKernelFinSumPermCoordinates, TauCetiKernelFinSumPermRange, TauCetiKernel_finSumPermHom_injective, TauCetiKernel_permCoxeterSystem_length_finSumPerm, TauCetiKernelInfiniteShiftAssociativity, TauCetiKernelFixedTailAdjacentOrder, TauCetiKernelFixedTailSameRow (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FullKernelGeneration.json), [proof](FusedCentrality/FullKernelGeneration.lean), [compilation evidence](evidence/FullKernelGeneration-compile.json).
