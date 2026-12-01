# Compiled local repair support

The complete repaired `ClosedMackeyComponentEvaluation.lean` compiles successfully
with native Lake, Lean `-j1`, and the shared compile lock. The main project was
read only throughout. No plan items, prerequisite IDs, repository files, or
reviewed statements were changed.

## Precise replacement

Use the complete repaired source or `repair.patch` in this directory. Relative
to the original source of SHA256
`79c5d6fe9c806edbb8173528f685da8a416c5f6699906d6ccbf16c95a78c8a74`:

1. Insert the two private helpers immediately before the reviewed theorem:
   `closedMackey_block_card` and `closedMackey_count_properties` (lines 101–143
   in the repaired source).
2. Replace the original comment starting “The canonical count section”, the
   `ParabolicDoubleCosetMatrices` call, `label`, `hlabel_d`, and `hlabel` with
   the repaired first-row construction at lines 276–302.
3. Keep the remainder of the proof, imports, `hsection`, `hfibers`,
   `Finset.sum_fiberwise`, tensor projector descent, and compression unchanged.

The final `#print axioms ClosedMackeyComponentEvaluation` is only an audit
command and may be retained or omitted during native adoption. The accompanying
patch includes it. The reviewed theorem type is byte-identical before and
after repair; its SHA256 is
`59e6f38bcf5d0d35078b6fcf0e081c0d31c71527ee82a851d69f22e4b217afdd`.

## Construction

`closedMackey_block_card` identifies the fiber of `finSigmaFinEquiv.symm` with
`Fin (k i)` using `Equiv.subtypeEquiv` and `Equiv.sigmaSubtype`.
`closedMackey_count_properties` bounds each intersection by this block card.
It sums all image intersections with `Finset.card_eq_sum_card_fiberwise`,
then uses `Finset.card_map`, `Fin.card_filter_val_lt`, and the established
bound `r ≤ m` to obtain total `r`. These helpers use ordinary existing
library declarations only.

The proof defines `label w` to be these intersection counts. The already
scheduled supplier `(hd α).2.2.1 w` provides the exact double-coset/first-row
iff; `Subtype.ext` and pointwise congruence give `hlabel`. Thus there is no
direct call to `ParabolicDoubleCosetMatrices` and no replacement dependency.

## Compiler evidence

From `/home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean`:

    flock /run/user/1000/leanworkflow-db657b240849bf78.compile.lock \
      lake env lean -j1 \
      --root=/tmp/fused-centrality-counterexamples/local-label-repair \
      -o /tmp/fused-centrality-counterexamples/local-label-repair/ClosedMackeyComponentEvaluation.olean \
      /tmp/fused-centrality-counterexamples/local-label-repair/ClosedMackeyComponentEvaluation.lean

Exit code: **0**. No warnings or errors. `full-compile.log` contains:

    'ClosedMackeyComponentEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound]

Source, object, log, original-source and endpoint hashes are recorded in
`source-hashes.json`. The compiled object is supplied as local support
only. The native driver owns adoption, its own compiler/axiom gates, and
proof credit.
