# Concrete Jimbo kernel and corner route

This elaborates the existing coverage route for native Step4. It is mathematical proof-route guidance, not additional Lean proof credit. Every map below must be implemented on the actual Hecke, word and corner objects. The original parameter arithmetic witnesses already appear in the accepted endpoint types.

## A word orbit is an actual parabolic permutation module

Let f be the increasing word with prescribed colour multiplicities, allowing zero multiplicities, and let P be its fibre stabilizer. Define the normalized q-symmetrizer e_P. For a minimal representative d of a right coset W/P,

    Tw_d · single(f,1) = single(f ∘ d⁻¹,1)

in Tau's Jimbo convention. This is a precise basis computation, not a claimed arbitrary-word permutation formula. In a reduced expression for d, each suffix is again minimal for W/P: otherwise a right descent in P of that suffix would give one of d. At each left-ascent step between two minimal representatives, the exchanged values belong to different fibres of the increasing word and the two current colours are increasing. Tau's increasing-colour generator case is swap-only. Induction proves the displayed formula with coefficient1 and no correction terms.

Minimal representatives correspond bijectively to words of the same multiplicities. Reuse the owner's finite parabolic table/orbit classification where applicable: singleton left blocks and the multiplicity right blocks identify these right cosets with one-hot column-colour data. The owner result supports zero parts. Prove only the needed word/canonical-representative bridge rather than rebuilding general table classification.

The general parabolic coset basis then makes evaluation h e_P ↦ h·single(f,1) a linear equivalence from the actual left ideal H e_P onto the fixed-weight word submodule. Check generator equivariance on that basis. This works for arbitrary compositions; the newer Young permutation-module theorem restricted to partitions is not silently used for an unordered composition.

A useful normalization alternative is to factor the full symmetric-group Poincare sum by its parabolic coset sum. Additive-length factorization gives

    sum_W Q^length = (sum_D Q^length)(sum_P Q^length).

The full sum is the nonzero quantum factorial at the original parameters. Thus the parabolic sum is nonzero, even with zero colour multiplicities. This can avoid needing a new arbitrary-composition factorial formula merely to normalize e_P.

## Antisymmetrizer annihilation of actual words

On N+1 positions, every increasing N-colour word has an adjacent repeated colour. The corresponding generator acts by q, while antisymmetrizer absorption gives −q⁻¹. Since q+q⁻¹≠0, the antisymmetrizer kills that basis word. It is central in H_(N+1), so the orbit-basis formula propagates this to every word of the same multiplicities. The weight orbits cover all words.

For more positions, keep the tail fixed and use the actual strand inclusion and generator action on the prefix. This proves annihilation by the embedded antisymmetrizer. Do not claim that the prefix antisymmetrizer is central in the larger full Hecke algebra.

## Allowed blocks are present, and forbidden blocks are in the kernel ideal

For a partition λ with at most N rows, take its row lengths as colour multiplicities and pad by zero colours. The row-superstandard vector in V_λ is a q-eigenvector for the row parabolic. The normalized row symmetrizer therefore fixes it, so its λ matrix block is nonzero. The preceding left-ideal/word-module equivalence shows this block is represented in the actual word space.

This can be checked directly with the split matrix equivalence. A nonzero idempotent E in a full matrix algebra gives a faithful left action on Mat·E: if A B E=0 for every B, matrix units and any nonzero entry of E force A=0. Consequently, an element of the actual word-action kernel has zero matrix component in every allowed λ block. No abstract kernel-classification premise is needed.

If λ has more than N rows, the column-superstandard tableau places the first N+1 labels in its first column. All prefix generators act by −q⁻¹ on its basis vector, so the antisymmetrizer acts there by the nonzero sign Poincare sum. Its λ matrix is therefore nonzero. A nonzero matrix generates its full matrix algebra as a two-sided ideal. The antisymmetrizer ideal contains every forbidden block and, by actual word annihilation and allowed-block faithfulness, contains no allowed block. This proves the concrete Jimbo kernel height cutoff.

Only the range needed by the target is necessary: m≥N+1. A shape with more than N rows automatically lies in that range. Avoid a broad reconstruction of quantum Schur–Weyl duality when the direct word argument closes the actual action kernel.

## Arbitrary-composition corner row bound

Apply the word-module equivalence to the block symmetrizer for r arbitrary positive blocks, now using r colours. Its left ideal is an actual r-colour word orbit. A nonzero corner component e_P V_λ would make that λ block present in this module. If λ had more than r rows, the embedded antisymmetrizer on r+1 strands would both annihilate the word module and act nontrivially in that block, a contradiction. Thus every nonzero corner label has at most r rows. When m=r this bound follows directly from the shape size; there is no need to form an out-of-range r+1-strand inclusion.

This supplies the unordered base-level bound used by MinimalKernelSpectrum without assuming a full q-Young rule.

## Restricted corner action and the original convention

For an actual idempotent e and x=e x e, annihilation of image(ρ(e)) is equivalent to annihilation of the entire word module, because ρ(x)=ρ(x)ρ(e). Thus the kernel of the actual corner action is e ker(ρ) e. Construct the corner action with its correct unit e and actual image module; do not substitute a newly named abstract ideal.

Tau's correction term is on decreasing colours, whereas CP's is on increasing colours. Pointwise Fin.rev on word colours conjugates the two actions. Check the three generator cases and the actual Hecke homomorphism generators. It also carries the block projector and its image to the corresponding CP object. The tensor/Finsupp-word basis equivalence supplies the remaining concrete presentation connection.

Combine this with the minimal scalar calculation and with the actual horizontal-strip branching route in horizontal-strip-route.md. Those intertwiners, the prefix/tail decomposition and the corner/tower inclusions remain genuine formal obligations. No conditional stand-in is counted as the final kernel theorem.

## Ideal generation without a full classification of corner rings

The following optional implementations preserve the English block-support
argument. They are routes, not registered Lean results.

At the minimal level the spectrum gives Xλ=cλ Eλ on each visible forbidden
block, with cλ nonzero, where Eλ is the matrix of e. On invisible blocks Xλ=0;
choose cλ=1 there. Choose an ambient central h whose forbidden-block matrix is
cλ⁻¹ times the identity and whose allowed-block matrix is zero. Then b=ehe is
a corner element. For any corner-kernel x, the actual word-action cutoff and
x=exe show, block by block, that bXx=x. Thus x belongs to the corner ideal of X.
The reverse containment is the actual annihilation of X. This explicit
pseudoinverse argument needs no separately constructed isomorphism
Eλ Matrix Eλ ≃ End(range Eλ).

At higher levels X need not be central. One can instead use simplicity of each
ambient full matrix block and then compress ideal expressions. Let J be the
ambient two-sided ideal generated by the actual ambient X. If a corner-kernel
x has nonzero λ-coordinate, its block is forbidden and visible, so the branching
argument gives Xλ≠0. Simplicity puts xλ in the ideal generated by Xλ. Coordinate
projection, central block idempotents and their finite sum give x∈J. This does
not assert that J equals the entire ambient tensor kernel: forbidden invisible
blocks can be absent from J.

To bring x∈J back to the corner ideal I, use the stronger span-induction
invariant: for all ambient a,b, the corner element e a y b e belongs to I.
For the generator y=X, e a X b e=(eae) X (ebe), since X=eXe. The invariant is
closed under addition and negation, and ambient left/right multiplication is
absorbed into a or b. Hence eJe⊆I. Since x=exe, this closes the desired corner
inclusion. All ring-membership and projection steps still need actual Lean
proofs; the main theorem must retain the concrete tensor action and generator.
