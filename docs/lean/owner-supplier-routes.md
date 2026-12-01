# Exact owner supplier routes

1 December 2026. Read the target project's `OWNER-DIRECTION.md` and `docs/lean/routing-notes.md`. This is supplier exploration outside the native workflow. No repository source, state, plan, or graph was edited; no upstream build was run. The accepted all-q argument remains unchanged. The existing `ParabolicOrbitTableClassification` and `ModuleTensorUniversalProperty` reuse routes are not reconstructed here.

## Verified environment and evidence

Owner source root: `/home/lazyinspirit/Projects/mackey-bimodule-diagrams-lean`; current Git HEAD `e365e037251b6961dd46aad7dd37066d28745dcf`. Its toolchain is Lean `4.36.0-rc2`, compiler commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`; its manifest **and actual mathlib checkout** pin `65d730f7150f21fdfa32f3e73a3f549c1f96a0e9`. This differs from the target project's native mathlib pin `048fffa1dbcd080d3058fab41d8c188168595c22`; do not mix their oleans merely because the Lean version agrees. Existing successful owner compilation is useful evidence, while actual native imports or retained proof-body reuse still need the narrow connection check authorized by the owner.

For each of the five endpoint suppliers below, I read `evidence/NAME-compile.json`, checked that its `source_sha256` equals the **current** source SHA-256, and read its exact theorem's axiom line. Every build and audit code is 0; each listed theorem reports only `propext`, `Classical.choice`, `Quot.sound`. Current `.olean` hashes and receipt hashes are recorded in [owner-endpoint-hashes.json](../../evidence/owner-mackey-suppliers/owner-endpoint-hashes.json). These receipts are exact existing compilation evidence; no new endpoint credit is inferred.

I also ran two tiny files against existing owner artifacts with `lake env lean -j1 /tmp/...`, without invoking `lake build` or recompiling an upstream module:

- [OwnerSupplierCheck.lean](../../evidence/owner-mackey-suppliers/OwnerSupplierCheck.lean), [log](../../evidence/owner-mackey-suppliers/OwnerSupplierCheck.log): imports the precise core modules, checks the declarations below and prints their axioms. Final invocation exited 0; listed declarations use only the same three standard axioms.
- [OwnerRegularDotConnection.lean](../../evidence/owner-mackey-suppliers/OwnerRegularDotConnection.lean), [log](../../evidence/owner-mackey-suppliers/OwnerRegularDotConnection.log): a concrete source-1 eligibility bridge applying the owner's singleton dot theorem directly. Exited 0 with standard axioms. A final invocation with an explicit `/tmp` package root retained its `.olean` under `/tmp`; local check source, artifact and log hashes are in [owner-local-check-hashes.json](../../evidence/owner-mackey-suppliers/owner-local-check-hashes.json). It is a supplementary local connection, not a reviewed native endpoint.

Current core source/olean hashes are in [owner-core-hashes.json](../../evidence/owner-mackey-suppliers/owner-core-hashes.json).


Supervisor scope note: the manuscript's general coefficient ring R carries through Section 2 unless explicitly restricted. In particular, do not read the report's phrase “the displayed classical picture is over C” as narrowing an arbitrary-R reviewed endpoint. The Complex-only assembled Mackey and curl theorems have precisely that limit; use the report's generic core route or an exact checked coefficient extension for any arbitrary-R endpoint. This note does not change the manuscript or grant Lean credit.

## 1. Regular-source-1 dots: the strongest immediate route

Use owner module `MackeyDiagrams.DotLabels` and the exact declarations:

- `MackeyDiagrams.Dot.evalUp_apply`: `d.evalUp R x = x * MonoidAlgebra.single d.element 1`.
- `MackeyDiagrams.DotLabel.upDrawing_basis`: evaluates an arbitrary finite eligible label as the sum of its supported coefficients times basis vectors at `x*d.element`.
- `MackeyDiagrams.DotLabel.upDrawing_compose`: stacking first label then second evaluates to `DotLabel.compose first second`, whose support products are ordered `d*e`.
- `MackeyDiagrams.DotLabel.upDrawing_identity`: coefficient-one identity label evaluates to the identity map.
- `MackeyDiagrams.LanguageChecks.singleton_dot_basis`: for `d : Dot a b`, coefficient `c`, basis element `x`, the singleton label evaluates to `c • Finsupp.single (x*d.element) 1`.
- `MackeyDiagrams.IndexedDrawing.eval_apply`: preserves the whole finite indexed drawing scope and evaluates it as the indicated finite sum.

**Exact generality:** all these declarations are `[CommSemiring R]`, not Complex-only. They apply directly to the manuscript's arbitrary commutative ring after retaining its semiring instance. The sign coefficients and averaging inverses are supplied values of R; the generic evaluator does not itself prove their algebraic identities.

**Minimal connection:** take the bottom subgroup as the source and any `a : ConjEmbedding ⊥ G`. Every `g:G` defines `Dot a a`: for `h:⊥`, `h=1`, so its intertwining equation is immediate. `OwnerRegularDotConnection.lean` compiles this exact construction and proves

```
(DotLabel.upDrawing (Finsupp.single (regularSourceDot a g) c))
  .interpret.eval.toLinearMap (Finsupp.single x 1)
= c • Finsupp.single (x*g) 1
```

by **direct application** of the owner's `LanguageChecks.singleton_dot_basis`. An antisymmetrizer or averaging sum then uses `IndexedDrawing.eval_apply` and finite linearity. Arbitrary-input equality follows by `Finsupp.lhom_ext`; no fresh diagram evaluator is needed.

**Boundary constraint:** this is the regular induction object with outer groups `G` and `1`, not the regular G–G bimodule. A general averaging idempotent e is legitimate there. On a nontrivial source J, each atomic dot still needs termwise eligibility; the antisymmetrizer must instead use the separate whole-algebra coupon evaluator when appropriate.

## 2. Classical transfer curl: exact existing theorem

`CurlWithCentralizingDot` in `Proofs/CurlWithCentralizingDot.lean:287` has current source SHA-256 `af589cfbb543e9fd4f48d6bed6c0b83c2241210deb689cf52827c58480fb988b`.

It takes arbitrary ambient group U, subgroups K,H,G, conjugators δ,α, an inner finite-index embedding K→H, and `a : MonoidAlgebra Complex H` commuting with the entire embedded `Complex[K]`. For a finite transversal T satisfying

```
∀ h:H, ∃! t:{t:H // t∈T}, h*t.val⁻¹ ∈ range(inner.toHom),
```

it proves centrality in `Complex[H]` of

```
trace = Σ t∈T, single t⁻¹ 1 * a * single t 1,
```

equality of the **actual** `ScopedDiagram.rightCurlUp` evaluation with the straight whole-algebra label, and the formula `x ↦ x * lift_outer(trace)`. It additionally proves representative invariance and the typed slide through a finite eligible outer dot label.

**Paper application:** set the supplier's K=paper J, H=paper W, G=paper W, both conjugators 1. Supply the paper antisymmetrizer a in `Complex[W]`, finite index and its commutation with `Complex[J]`. The source uses representatives of cosets `J t`; the paper uses d representing `dJ`. Choose **t=d⁻¹**. Then `t⁻¹ a t = d a d⁻¹` exactly; no coefficient changes or averaging normalization occur. Outer identity transport makes `lift_outer` the identity. This supplies the entire classical transfer-curl interpretation and centrality once those elementary identifications are compiled.

**Precise limit:** the public theorem is **Complex-only**. Its private helper `CurlWithCentralizingDotSupport.trace_central` is also Complex-only and private; do not cite it as a generic exported supplier. The public theorem does not prove the all-R Hecke norm or its quantum cup. A proof-preserving coefficient generalization, if needed, is a separate checked adaptation, not an automatic specialization. The generic core `AlgebraUpDot.eval_apply`, `AlgebraUpDot.whisker`, `RightCurlLabel.algebraDot`, and `ScopedDiagram.rightCurlUp` already support `[CommSemiring R]`, but their mere definitions do not furnish the omitted generic curl-evaluation theorem.

## 3. Mackey diagrams: use the generic-ambient theorem for the picture

`GeneralizedMackeyDecomposition` in `Proofs/GeneralizedMackeyDecomposition.lean:420`, source SHA-256 `044084754209ae3de60b4056dbe9a817bdf369063bb483e8ffaa6e945a2557b2`, is an especially direct owner supplier for `ClassicalParabolicMackeyDecomposition`.

It works for **any ambient group U**, with subgroups K,H,G and specified quotient section σ for the double cosets. It supplies the actual typed diagram projections and inclusions, pointwise-finite identity sum, diagonal and off-diagonal identities, an equivariant complex-linear equivalence from the ambient group algebra to the dependent direct sum, and the natural functor isomorphism.

**Exact match:** use U=the finite symmetric group, supplier K=paper P, H=paper J, G=top/ambient W, conjugators 1, and feed the matrix-indexed quotient representatives through the already prepared owner table classification. The supplier's left intersection embedding becomes inclusion of `L=P∩dJd⁻¹`; the right embedding is conjugation by `d⁻¹`. Its boundary words are exactly

```
Word.tensor (Word.down a) (Word.up b)
Word.tensor (Word.up (l j)) (Word.down (r j)).
```

The theorem's `coordinates` uses `Generator.mixedEquiv` and `MonoidAlgebra.coeffLinearEquiv`; its explicit equivariance property checks the right action uses an inverse. This avoids transporting the entire picture through finitary permutations of Nat. Reindex its dependent direct sum along the actual quotient/table equivalence and identify its section with the manuscript's d_α. It does **not** force canonical minimum/length conclusions: those remain the separately routed type-A connection.

**Limit:** the exported assembled theorem is Complex-only. The manuscript's displayed classical group-algebra picture is over C, so that application is exact. It cannot, by itself, discharge an arbitrary-R classical Mackey translation.

For an arbitrary-R translation, reuse the already generic core instead of pretending the Complex theorem was generalized:

- `MackeyDiagrams.Biset.Hom.inclusion_projection`;
- `MackeyDiagrams.Biset.Hom.projection_between_disjoint`;
- `MackeyDiagrams.Biset.Hom.sum_partition_projections`;
- `MackeyDiagrams.orthogonalDirectSum` and `MackeyDiagrams.orthogonalDirectSum_apply`.

These are `[CommSemiring R]` and were import/audit checked. Supply the actual equivariant injective basis maps of the double-coset pieces, finite fibers and unique range partition. They deliver the orthogonal projector identities and direct-sum equivalence with the prescribed coordinates. These hypotheses are concrete combinatorial connections, not assumptions to leave in the main endpoint. They are not a complete already-instantiated Mackey theorem on their own.

## 4. Canonical finite-parabolic representative supplier and empty blocks

`MackeyDecompositionWithParabolicRepresentatives` in `Proofs/MackeyDecompositionWithParabolicRepresentatives.lean:303`, source SHA-256 `b77b12d5d1d0c28fce18ce7a3edb7919c1832eb829044077d3a7fff5cd1de574`, supplies matrix classification, ordered-matching **rank equations**, intersections, and the complex-valued functor decomposition in one result.

Its ambient group is `Equiv.Perm Nat`, the conjugators are in the subgroup generated by swaps, and the finite parabolics are products of `blockSym` on finite subsets of Nat. It requires:

- every listed ambient block D_i, row block A_a and column block B_b is nonempty;
- pairwise disjointness within each family;
- the three families cover the **same** finite carrier X;
- the stated subgroup equalities and conjugate inclusions.

For the paper P\W/J matrix, use row blocks=paper P-blocks and column blocks=the selected r-set and its complement; the manuscript's 2×r matrix is the transpose of this convention. Set both conjugators 1. For m>r all listed blocks are nonempty. For **m=r**, omit the empty complement block (or handle J=W separately) and use a local zero-column insertion/removal equivalence if the target keeps a fixed two-row count matrix. Do not submit an empty block to this theorem. The owner's earlier Kronecker table supplier handles zero parts, but that does not erase this distinct theorem's hypotheses.

For a target stated using `Equiv.Perm (Fin m)`, a finite-support extension equivalence and its induced group-algebra/bimodule transport must be supplied. This is why the arbitrary-ambient `GeneralizedMackeyDecomposition` is a shorter picture route, with this specialized theorem reserved for ordered-matching support if useful. No Coxeter length minimality or q-Hecke multiplication follows merely from its ordered rank equations.

## 5. Ordinary parabolic curl index and factorization

`ParabolicCurlsFromBlockRefinements` (`Proofs/...lean:696`), source SHA-256 `205e414e0fc961e67139ceb6ae17445466edb3f654d08f16f6bd55293de3e005`, supplies:

- the elementary merge index `relIndex(blockGroup P, blockGroup(merge P A B)) = choose(|A|+|B|,|A|)`;
- the factorial ratio for an inclusion of finite-parabolic block partitions;
- equality of both actual index-valued curl evaluations with index times identity;
- existence of a block-merge path, its product-of-binomial scalar, and equality with the nested curl.

`ParabolicCurlFactorization` (`Proofs/...lean:184`), source SHA-256 `471a5ea7e8535c24f2a07320ad809620cf7be951800cda1517f17effd9d0010a`, includes those results and the additional actual tower comparison for `A≤B≤H`, scalar `[H:B][B:A]`, and both oriented evaluated-diagram identities.

Both use finitary permutations of Nat. Their partition data are `Finset (Finset Nat)`: all listed blocks are nonempty, disjoint and cover the carrier; the **empty family on the empty carrier is allowed**. The coefficient-valued diagram assertions are Complex-only; the factorial-ratio assertion is in Rat and the merge/relative-index equalities are natural-number statements.

**Paper application:** take supplier H=paper P and K=paper surviving intersection `∏ Sym(B_i\{selected_i})`; use identity conjugators. The coarser partition X is the paper's blocks. The finer partition Y contains each selected singleton and every nonempty remainder block. For k_i=1, omit the empty remainder. Disjointness prevents unintended duplicate blocks. The factorial ratio reduces locally to `∏ k_i` via `k_i! = k_i*(k_i−1)!`; this proves the q=1 index and supplies the exact ordinary curl interpretation. No nonempty-complement assumption is needed here.

**Important limit:** these are ordinary subgroup indices and unweighted classical curls. They do **not** prove `Σ q^{2ℓ(u)}=∏[k_i]_{q²}`. The all-q `ParabolicCurlPoincareIndex` still needs the concrete length distribution on minimal coset representatives, using the already prepared type-A shuffle/length suppliers and product-of-sums. The owner theorem can supply its q=1 geometric/index clause, but not replace the weighted count.

## Recommended native routing

1. Reuse `DotLabel`/`IndexedDrawing` and the compiled source-1 eligibility connection for `RegularInductionDotEvaluation`; retain the finite scoped drawing, rather than reconstructing an algebra-only evaluator.
2. Connect the manuscript's C-valued classical picture to `GeneralizedMackeyDecomposition` with the existing owner table section; use the generic core for any stronger arbitrary-R translation.
3. Use `CurlWithCentralizingDot` for the exact C-valued transfer curl after the t=d⁻¹ change of transversal. Keep all-q norm/cup proofs separate.
4. Use `ParabolicCurlsFromBlockRefinements` (or `ParabolicCurlFactorization` if tower diagrams are part of the endpoint) for the classical surviving curl/index clause, explicitly omitting empty refinement blocks.

These are candidate exact connections with verified suppliers and one compiled local regular-dot bridge. Native workflow compilation, endpoint review, provenance intake and graph credit remain authoritative. No main theorem credit is claimed here, no endpoint is weakened, and no unproved interface is proposed as a substitute for the all-q centrality proof.
