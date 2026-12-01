# Unequal-parameter route for `ParabolicHeckeSubalgebra`

**Conclusion:** the proposed operator adaptation is mathematically sound and sufficient. The smallest new mathematical ingredient is the equality of odd components of conjugate simple generators. One-dimensional component characters prove it; the full Coxeter conjugacy classification and a direct-sum abelianization theorem are unnecessary. The remaining work is actual Lean authoring/connection, not an established unequal-parameter theorem already present in the inspected Tau Ceti files. No compilation or formal proof is claimed here.

## Exact endpoint and source boundary

Read `docs/lean/routing-notes.md` completely and `state.json`'s plan and translation of `ParabolicHeckeSubalgebra`. Its selected source is the **Definition** at https://alphabetamath.cc/item/def-hh-parabolic-hecke-subalgebra-and-induced-module. It references the universal Coxeter presentation and generic standard-basis/freeness justifiers, rather than the manuscript's type-A theorem. The translated endpoint has finite S, arbitrary Coxeter matrix (including infinite entries encoded by 0), potentially infinite W, ambient odd-edge classes C, Laurent coefficient ring `R = AddMonoidAlgebra Int (C →₀ Int)`, and the explicit quadratic-product/braid `RingQuot` presentation. It also requires the restricted-presentation embedding, its exact image and standard basis, both finite-support coset coordinate expansions, balanced induction, and restriction. The same ambient parameters are inherited by J; they must not be replaced by independent parameters on the possibly finer odd-component partition of J.

The native source root used below is
`N=.lake/packages/TauCeti/TauCeti/GroupTheory/Coxeter/`, and the historical checked source root is
`A=.lake/prerequisite-investigation-snapshot/tau-port/TauCeti/GroupTheory/Coxeter/Hecke/`.
Both are relative to `/home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean`.

## 1. One small component-character lemma

Write `[i]` for the ambient odd-edge class of i. For any fixed C, assign the simple generator i the element

`epsilon_C(i) = Multiplicative.ofAdd (if [i]=C then 1 else 0 : ZMod 2)`.

This assignment is Coxeter-liftable. For `m_ij=0` the power relation is tautological. For positive even m it vanishes in Z/2. For odd m, either i=j (the two assigned values agree) or the edge itself identifies `[i]=[j]`; the sum of the two assigned values is again zero. Thus the existing universal property gives
`chi_C : W →* Multiplicative (ZMod 2)`.

If `simple i * w = w * simple j`, applying chi_C and cancelling chi_C(w) gives `epsilon_C(i)=epsilon_C(j)`. Choose `C=[i]`. If the two classes differed, their additive images would be 1 and 0, a contradiction. Consequently `[i]=[j]`. In the endpoint Laurent ring, v_i, vInv_i, and therefore `c_i=v_i-vInv_i` are literally equal whenever the classes agree. No monomial independence, nonzero-divisor property, or parameter inversion argument is needed for this equality.

Concrete supplier: native mathlib `Mathlib/GroupTheory/Coxeter/Basic.lean:326` (`CoxeterSystem.lift`) and `:340` (`lift_apply_simple`). It expects `(f i*f j)^m_ij=1` for all pairs, so diagonal and m=0 cases must be included. `Relation.EqvGen` and `Quotient.sound` handle a single odd edge. The character can be proved for arbitrary S: the endpoint's finite-S assumption is not used here.

This is smaller than building `W → ⊕_C Z/2` and proving basis-vector injectivity. The latter is also correct, but adds unnecessary Finsupp bookkeeping.

## 2. Adapt the existing regular operators

Define
`L_i(e_w)=e_{s_i w}+ (if i is a left descent of w then c_i e_w else 0)`,
with the mirrored right operator R_j using c_j. Work over any commutative semiring with a coefficient function c constant on the odd classes; specialize to the endpoint's commutative Laurent ring afterward.

Native `N/Hecke/Operator.lean` has the exact equal-parameter templates:

- `:79,:87`: operator definitions; replace the single scalar c by c(i).
- `:95–145`: basis-vector formulas and quadratic relations; use c(i), with the proofs otherwise unchanged in substance.
- `:152–176`: `commute_heckeLeftMul_heckeRightMul`. This is the sole substantive adaptation. The old proof splits on four descents. In exceptional branches `StrongExchange` gives `s_i w=w s_j`; invoke Section 1 to rewrite c_i=c_j before its final cancellation.
- `:179–197`: `ext_of_commute_heckeRightMul`; the reduced-word/right-descent induction still works, since its step uses an increasing multiplication, whose coefficient is 1.
- `:201–209`: reduced words applied to e_1; every step increases length, so unequal coefficients do not appear.
- `:214–226`: braid relations; both products commute with all right operators and agree on e_1. The proof adapts unchanged once the preceding results are available.

To see exactly why there is no hidden parameter obstruction, the commutator on e_w is

`c_i(1_{L_i(w s_j)}-1_{L_i(w)}) e_{w s_j}
 + c_j(1_{R_j(w)}-1_{R_j(s_i w)}) e_{s_i w}`.

Length cases either make both differences zero, or identify the two basis vectors and require precisely c_i=c_j. Commutativity of the ground semiring handles mixed products c_i c_j. No finite-W assumption, unit parameter, or ambient semisimplicity enters these operator proofs.

Exact unchanged group suppliers are native `N/StrongExchange.lean:508`, `simple_mul_eq_mul_simple_of_length_eq`, and `N/Matsumoto.lean:186`, `isReduced_braidWord`.

## 3. Connect directly to the endpoint's actual quotient

Do not claim the equal-parameter `M.HeckeAlgebra c` is the endpoint algebra. It is not. Instead construct the regular representation of the **actual `RingQuot rel` in the reviewed translation** using `RingQuot.liftAlgHom` and `FreeAlgebra.lift`, sending its generator i to L_i.

Prove v_i*vInv_i=1 by `AddMonoidAlgebra.single_mul_single` and cancellation of the opposite exponents. The quadratic operator identity then proves `(L_i-v_i)(L_i+vInv_i)=0`. The adapted braid identity proves the other defining relations. Conversely the quotient's quadratic-product relation expands to `T_i²=(v_i-vInv_i)T_i+1`. The quotient's guarded braid relations give all braid pairs: missing diagonal pairs and m=0 pairs are tautologies, not extra assumptions.

Reuse native `TauCeti.existsUnique_reducedWordLift` (`N/Matsumoto.lean:192`) for reduced-word independence. It is parameter-free. Connect its lift explicitly to the endpoint's chosen reduced-word `Tw`, rather than silently changing that definition.

The exact historical proof templates are:

- `A/Basic.lean:246–279`: Tw, reduced-word independence, and length-additive multiplication.
- `:283–315`: four generator multiplication rules; replace c by c_i at the one generator being multiplied.
- `:317–355`: span stability and `span_range_Tw`; these require no coefficient uniformity.
- `A/Basis.lean:75–126`: regular representation, its e_1 evaluation, independence by composition with the Finsupp basis, and `basisTw` from independence plus spanning.

Only these focused pieces are needed; there is no need to port unrelated rank, coefficient-extraction, matrix, type-A, or whole-library modules. The native Hecke directory inspected contains Operator and Matrix, but not the generic quotient Basic/Basis; the latter are historical source templates, not native ready-made unequal-parameter suppliers.

## 4. Restricted algebra and parabolic basis

Use the same construction over the **same R**, restricting `c_i`, v_i and vInv_i along `JType.val`. Odd-edge constancy is inherited. This does not require distinct restricted odd components to have distinct parameters.

Native exact group suppliers in `N/Restriction.lean` are `parabolicHom` at :91, generator and word formulas at :97,:103, `range_parabolicHom` at :143, `length_parabolicHom` at :198, `parabolicHom_injective` at :205, and `isReduced_map_iff` at :212. They need no finite W. The last three give the Coxeter subgroup identification and equality of the restricted and ambient reduced lifts.

The quotient generator inclusion respects the relations and sends restricted `T_u` to ambient `T_phi(u)`. The ambient standard basis and injectivity of phi then prove algebra embedding injectivity by expansion in the restricted standard basis. Its image is the algebra adjoined by the J-generators and is also the R-span of the parabolic ambient basis vectors. Transport the restricted basis along `phi : W_restricted ≃ W_J` and the algebra embedding to obtain the exact `Module.Basis WJ R Hj` requested by the endpoint. This avoids reconstructing the owner's finite permutation-table results, which do not supply this universal Coxeter statement.

## 5. Both freeness clauses without rebuilding Hecke theory

The endpoint DR is the **left-ascent** subtype and occurs in sums `k_d*T_d`; DL is the **right-ascent** subtype and occurs in sums `T_d*k_d`. Keep these explicit sides: the existing API `IsMinimalCosetRep` is defined using right multiplication and therefore directly corresponds to DL, not DR.

Native `N/Parabolic.lean` provides:

- :338 `isMinimalCosetRep_iff` (no right descents);
- :307 `length_mul_of_isMinimalCosetRep`;
- :386 `minimalCosetRepProdParabolicEquiv`, identifying DL×W_J with W;
- :507 `length_mul_of_forall_not_isLeftDescent`;
- :520 `existsUnique_mem_parabolic_mul`;
- :538 `parabolicProdEquiv`, identifying W_J×DR with W.

Strict-ascent predicates in the reviewed endpoint agree with no-descent predicates by the existing length ±1 lemmas. Reindex the ambient R-basis using these product equivalences and curry the Finsupp coordinates. Convert each inner `W_J →₀ R` coordinate to its Hj element using the parabolic basis. The length-additive multiplication theorem identifies the resulting sums with exactly `Σ k_d*T_d` and `Σ T_d*k_d`. Reversibility of the coordinate maps proves existence and uniqueness. No finite-W assumption, finite-coset sum, or additional abstract freeness premise is needed. The endpoint only asks for the unique Finsupp expansions; a new global noncommutative module-basis framework is unnecessary.

## 6. Preserve existing owner tensor proofs

`OwnerReuse/ModuleTensorUniversalProperty.lean:9` is the owner's general noncommutative balanced tensor universal property, not limited to group algebras. `verification/OwnerTensorConnection.lean:29` uses it directly. Prefer it for the induction universal-property clause, instantiate the right H_J-action on H by multiplication, and descend the commuting left H-action on pure tensors. Its action laws are proved by the universal property. If retaining the translation's alternative quotient of `M →₀ H` by an H-submodule, connect that quotient to the owner's tensor via the two universal properties, or prove the required action locally; do not describe the two quotient presentations as definitionally equal. Restriction is the existing pullback action along the proved inclusion. These final clauses do not solve the missing unequal-parameter basis and must not be counted as doing so.

## Honest outstanding Lean obligations / exclusions

The component characters and conjugate-simple component lemma, unequal regular operators and commuting/braid proofs, actual quotient regular representation and standard basis, restricted embedding/image/basis, and the two coordinate transports above still need Lean authoring and kernel checking. This report has not compiled them. Existing equal-parameter declarations remain exact templates or group-theoretic suppliers, not proof credit for the unequal theorem. I found no exact unequal-parameter basis supplier in the inspected native/snapshot Hecke directories or the targeted owner proof trees; this is not a worldwide repository-exhaustion claim.

All of this can be local helper structure under the already planned `ParabolicHeckeSubalgebra` endpoint. Nothing here requires narrowing its universal scope, adding a conditional premise, changing the manuscript's centrality proof, or creating a new native plan item. The endpoint itself, not the main theorem, owns this formal-connection obligation. No native state, source library, or repository file was modified; no workflow or additional agent was launched.
