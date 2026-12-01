# Original-question verification is complete

All 43 native endpoints and the final dependency graph have passed, including FullKernelGeneration for the original Conjecture 9.2. The full two-workspace replay has passed 67 exact-type/recursive-axiom checks, and both closed kernel wrappers compiled. See [KERNEL_COMPLETION.md](KERNEL_COMPLETION.md), [WORKSPACE_REPLAY.md](WORKSPACE_REPLAY.md) and the [replay receipt](../evidence/workspace-verification/receipt.json). Only the three permitted standard axioms occur. Native Step 5 remains deferred; site checker acceptance is a separate integration process.

The remaining content below preserves the earlier centrality-only verification record.

# Verification

Native Lean Steps 2–4 are complete. All **29 manuscript endpoints and four shared prerequisites** have accepted translations, compiled proofs, standard-axiom audits and final coverage from the same continuing coordinator. The exact main theorem is [FullCentrality](../FusedCentrality/FullCentrality.lean), over arbitrary commutative rings with the stated unit assumptions, in the actual type-A Hecke algebra and its idempotent corner.

The pins are Lean **4.36.0-rc2**, mathlib `048fffa1dbcd080d3058fab41d8c188168595c22`, and Tau Ceti `b2350004c40546f72a9ed4f47921b94b9517174e`.

- [Native state](../state.json) and [final proof graph](../proof-graph.json): all 33 registered source hashes and actual supplier connections.
- [Standalone replay receipt](../evidence/replay-build/receipt.json): all 33 endpoints and the aggregate library built through Lake, with actual source/olean hashes and individual logs.
- [Final audit receipt](../evidence/final-audit/receipt.json): 33 strict `@Declaration` aliases at the exact reviewed types, plus both closed submission candidates. This detects extra generalized proof parameters. All axiom outputs contain only `propext`, `Classical.choice` and `Quot.sound`.
- [Exact endpoint audit source](ExactEndpoints.lean) and [audit output](../evidence/final-audit/ExactEndpoints.log).
- [Archived local sources and artifacts](../evidence/verified-local-closure.tar.gz), with [archive digest](../evidence/verified-local-closure.json). Pinned supplier closures and their own receipts are linked in [FOUNDATIONS.md](FOUNDATIONS.md).
- [English–Lean correspondence](ENGLISH_LEAN_MAP.md) and [actual owner-proof reuse](OWNER_PROOF_REUSE.md).

The final native audit prompted three local connection repairs. Their sources, successful independent checks and native adoption are retained under `evidence/local-cut-repair/`, `evidence/local-label-repair/` and the native receipts. All reviewed statements were preserved. The final graph has no outstanding repairs or blockers. Historical `proofRepairs` entries in native state retain this history.

Native **Step 5 is deliberately deferred**, as requested. Therefore `state.complete` remains false: this is not missing mathematical proof credit. The separately completed standalone replay and final built-artifact audit above are not labelled native Step 5.

## Reproduce

Install elan, then in a fresh checkout run:

```sh
lake update
lake exe cache get
python3 scripts/build-verified-project.py
python3 scripts/audit-verified-project.py
python3 scripts/archive-verified-artifacts.py
```

The replay builds one module target at a time before the aggregate, keeping memory use bounded. The saved local workspace used existing caches with the owner checkouts mounted read-only. One IR hash-metadata refresh required an 876KB private cache overlay; [the record](../evidence/replay-build/cache-overlay.json) explains this machine-local detail. No proof source or dependency pin was changed for that repair. Fresh writable dependency caches do not need this overlay.

To rebuild the English PDF, run `bash scripts/build-english.sh`; see [English build instructions](../english/README.md).

## Source status and correction

The [open-status dossier](../sources/open-status-check.md) records the 2026 paper still conjecturing centrality and the live LeftToSolve responses. The result solves CP Conjecture 9.3, not the distinct kernel-generation Conjecture 9.2.

The earlier centrality audit recorded a normalization wording issue in CP, proof of Proposition 9.5(1): a nonzero generator of a one-dimensional semisimple ideal is a scalar multiple of a minimal central idempotent, not necessarily itself idempotent. In ℂ[S₂], `(1−s)²=2(1−s)`. The source's centrality conclusion is unaffected. The [source record](../sources/README.md) and [compiled normalization endpoint](../FusedCentrality/OneDimensionalIdealNormalization.lean) retain the correction and example.

The kernel-generation extension found additional correctable errors in the source proofs. Its [classical audit](../docs/kernel-generation/classical/AUDIT.md) and [quantum audit](../docs/kernel-generation/quantum/complete-kernel-proof.md) record exact locations, source-satisfying examples and corrections. The new combined manuscript supplies its own corrected propagation proof. These findings do not invalidate the existing centrality proof.
