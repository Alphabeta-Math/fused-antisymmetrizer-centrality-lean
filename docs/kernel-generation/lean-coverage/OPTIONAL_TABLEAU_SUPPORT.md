# Optional checked support supplied by the root supervisor

A separately prepared pure tableau-extension helper is now retained inside the
project. This is optional reusable support, not native proof credit and not a
replacement for your assigned coordinate/weight task.

Source: /home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean/docs/kernel-generation/lean-coverage/PrefixReadingExtension.lean
Receipt and actual binary: /home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean/evidence/optional-tableau-extension/
Source SHA256: 4566addc53b1b109a8dc78e765ea862e2e49daf2cd2ddb96c4fc053d88db2f28

At the exact kernel pins, it compiled through the shared slot with exit 0.
All four declarations were recursively axiom-checked, permitting only propext,
Classical.choice and Quot.sound. They are in namespace OptionalTableauExtension:

- extendPrefixReading h S : StandardYoungTableau lam, for h : mu <= lam;
- extendPrefixReading_prefix preserves numeric labels on mu;
- extendPrefixReading_tail_ge puts every complementary label >= mu.card;
- extendPrefixReading_tail_strict orders the complement by readingIndex lam.

The construction is generic and includes empty prefixes/tails. It uses
sumCompl and ranked tail reading indices. It can provide the Psi=1 witness.
Inspect its exact type and reuse where applicable, checking the small connection
needed. If copying into local support, preserve attribution/hash and omit the
import/#print commands from the support body. Do not import a missing external
scratch binary or assume an unproved interface. Keep the existing assignment
and actual full endpoint; the native driver still owns proof credit.
