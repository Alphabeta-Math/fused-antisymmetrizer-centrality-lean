# Optional checked row-reading prefix extension

This is optional scratch support only; it is not a registered native proof or a claim of endpoint credit. No project sources, workflow state, or live author files were modified.

`PrefixReadingExtension.lean` constructs `OptionalTableauExtension.extendPrefixReading h S : StandardYoungTableau lam` for arbitrary Young diagrams `μ ≤ lam` and arbitrary `S : StandardYoungTableau μ`. It requires no nonempty or horizontal-strip assumption. The accompanying public theorems are:

- `extendPrefixReading_prefix`: every cell in μ retains its original numeric label;
- `extendPrefixReading_tail_ge`: every complementary cell has label at least μ.card;
- `extendPrefixReading_tail_strict`: complementary labels increase strictly with `YoungDiagram.readingIndex lam`.

The construction partitions λ's cells by μ membership using `Equiv.sumCompl`, uses S on the prefix, ranks complementary reading indices using `Finset.orderIsoOfFin`, and joins the two finite equivalences with `finSumFinEquiv`. Standardness follows from product-order monotonicity and the Young diagram lower-set property. Empty diagrams and empty tails are included.

Compiled successfully (exit 0) through the shared compile-slot wrapper in the formalization-kernel Lake environment: Lean 4.37.0-rc1, TauCeti 91605393c18907b1fc127e1cd437538ba3767ebd, mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. `attempt-final.log` retains the successful output. All four public declarations were checked with `#print axioms`; each has exactly `propext`, `Classical.choice`, `Quot.sound`.

`receipt.json` records the exact command, cwd, selected revisions, source and actual generated .olean hashes, plus directly imported source/artifact hashes. `check.py final` repeats the recorded check from any working directory, using the required wrapper and kernel environment. Earlier attempt logs retain the elaboration history; only `attempt-final.log` is a successful verification receipt.

Source SHA256: `4566addc53b1b109a8dc78e765ea862e2e49daf2cd2ddb96c4fc053d88db2f28`.
Artifact SHA256: `9b0ef533ec81a6f92ddba055f09f77b189ea01731a6504a01aaf5c45e990c454`.

Remaining connection: this helper proves only the combinatorial extension requested. Relating it to the native fixed-tail witness, seminormal Ψ coefficients, or FullKernelGeneration remains the official author's task. No such broader claim is made here.
