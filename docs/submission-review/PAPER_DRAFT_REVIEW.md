# Independent Left to Solve paper-draft review

**Decision: REPAIR the submission text. The mathematical scope and substantive
claims match the current compiled Lean endpoints.** No Lean-proof repair is
requested. Three concrete text/schema repairs follow.

Reviewed read-only:

* `submission/kernel/PAPER_DRAFT.md`, SHA256
  `6847a1cb0fe58698de5dd48f81a0c7ea3bc2c49cf122c0b3a928f9e64871fc8a`.
* `FusedCentrality/FullKernelGeneration.lean`, SHA256
  `f5c25640f694b6c69ea661d16c53a3208b76c0e584828d3cb443c615b0ff1b84`.
* Linked theorem statements, source-matching native build/axiom receipts,
  the English–Lean map, original-question and source/status notes.
* Live `https://lefttosolve.com/papers/how`, successfully read through the
  web retrieval tool. It requires AI preprocessing drafts to carry
  `status: ai-draft` and an author line identifying the text as an AI draft.

## Concrete repairs

1. **Required AI-draft metadata is missing.** The frontmatter lacks status
   and says only `author: Alphabeta-Math`. Add `status: ai-draft` and an
   author line explicitly identifying this text as an AI draft. Keep Ian
   Xiao/Alphabeta-Math credited as owner/author of the result in the text.
   This follows `/papers/how`, not a change of proof ownership.

2. **Most inline mathematics has no math delimiters.** Examples are line
   21's `(N\ge2)`, `(n>N)` and `(k_1\ge\cdots\ge k_n>0)`, plus `(a_r)`,
   `(X)` and `(T_w,T_{w^{-1}})` later. These are literal parentheses rather
   than `\(...\)`. Convert them to supported math delimiters so the draft
   does not expose raw TeX. Its display equations and the one correctly
   delimited `\(\rho_{N,n}\)` show the intended convention.

3. **State the antisymmetrizer normalization explicitly.** Replace the
   unqualified “a_r is the antisymmetrizer” with, or add immediately,

       a_r = sum_(w in S_r) (-q^-1)^ell(w) T_w.

   This is the source's UNNORMALIZED sum and exactly the compiled
   `parabolicEigenSum ... (-(q^-1))`. The later exact scalar
   s_lambda/(beta s_nu) depends on this convention: using the normalized
   sign idempotent changes it by the sign Schur factor. Kernel generation
   is invariant under that nonzero scaling, but the paper's explicit scalar
   and exact-source-generator claim should be unambiguous.

## Exact theorem correspondence

The final `FullKernelGeneration` is a closed theorem with two parameter
arms. Its endpoint quantifies N with `2 ≤ N`, every n with `N < n`, positive
k and `Antitone k`. The complex arm covers q²=1 or no positive power of q²
being one; the rational-function arm uses `RatFunc Complex` at its unit X.
Thus the stated C and C(q) scope, including q=±1, is accurate. There is no
extra kernel-classification or q-Pieri hypothesis on the final theorem.

The endpoint uses the actual presentation-defined type-A Hecke algebra and
normalized block projector. Its list word matches the draft's one-based
product T_(b_i)...T_i in increasing block order. Gamma^-1 is a `Units`
algebra inverse. The initial element is included by the actual disjoint-
block map and multiplied by the suffix projector, with proved strand-count
transport. The empty suffix n=r is covered.

The action is concrete: Jimbo on words, conjugated by pointwise colour
reversal and the tensor-basis equivalence, then restricted to the range of
the block projector. The endpoint proves its exact two-sided kernel ideal
and a quotient K-algebra equivalence to `AlgHom.range rho`. It explicitly
specifies that the quotient representative x maps to rho(x).

The draft correctly limits the formal assertion to kernel and quotient-to-
image. It attributes the quantum-group centralizer identification to CP
Theorem 5.1 and does not claim that this centralizer identification is
formalized by the endpoint. `MinimalKernelGeneration` has no sortedness
hypothesis on its r blocks, supporting the stronger unordered base-level
claim. The higher result retains sortedness. No centrality claim is made
for the included generator at higher levels.

## Proof-mechanism correspondence

The displayed beta compression and centrality links concern actual Hecke
operators and evaluated maps, with the correct scalar. The trace-duality,
Higman and relative-norm declarations support the stated PBW trace-dual and
rank-one parabolic-idempotent explanation. The dual leg is T_(w^-1), not
an algebra inverse, and there is no extra spectator dimension.

`FirstColumnSignRestriction` identifies the signPart range with the
column-deleted tail module. `MinimalKernelSpectrum` gives the actual height
bound and exact nonzero Schur ratio on every nonzero height-r corner, with
repair 3's normalization. The actual word-action cutoff is proved by the
base-development helpers, rather than assumed.

The sorted predecessor, ordinary prefix restriction, positive weighted
horizontal-strip injection, projector splitting and compressed matrix-unit
ideal calculation described by the draft occur in the current full theorem.
The draft correctly permits nonscalar higher included generators and does
not claim an unnecessary full signed q-Pieri theorem. The English–Lean map
records the Murphy-coordinate first-column adaptation and the positive-edge
formal decomposition.

## Actual compilation evidence, credit and status

I read native receipts for FullKernelGeneration, MinimalKernelGeneration,
MinimalKernelSpectrum, SortedHorizontalStripPredecessor,
FirstColumnSignRestriction, HeckeCanonicalTraceDuality,
MatrixUnitHigmanTrace, RelativeNormCharacterFormula,
ExactParabolicCompression and FullCentrality. Each source hash matches its
current file, every build exit code is zero, and every recursive axiom output
contains only propext, Classical.choice and Quot.sound. The current full-
theorem hash matches its native proof credit and successful compiler receipt.

I did not rebuild anything. The current state lists 43 proved endpoints.
The graph-verification flag had become true by the review read; standalone
replay remained a separate final operation. The intentional pending-final-
check notice is appropriately conservative and is NOT a defect. Keep it
until the responsible checks finish. No Left to Solve checker acceptance
or opened PR is claimed, and this review authorizes neither.

The two-toolchain wording correctly distinguishes historical centrality
endpoints from the ten new kernel endpoints. Existing owner proofs and the
matrix-unit helpers retain revision/attribution comments. Ian Xiao, the
agent/model contributors, native proof roles and prior CP/GP, Lean/mathlib
and TauCeti work are credited. I found no solver/prior-work credit mismatch;
the AI text-author line still needs repair 1.

The source/status paragraphs correctly distinguish Conjectures 9.2 and 9.3,
identify the 2026 primary-source conjectures, and retain bounded reading
limits rather than asserting exhaustive worldwide priority. The old
centrality-only proposal is not misrepresented as a submitted or accepted
kernel-generation PR.

## Reading limits

This was a read-only claim/correspondence audit. I did not run the pending
standalone replay or site checker, revalidate public-link availability,
open a PR, change native state, edit repository files or spawn agents.
The local LaTeX build log records a 12-page combined PDF, matching the draft.
No new English mathematical acceptance is inferred solely from finite tests.
