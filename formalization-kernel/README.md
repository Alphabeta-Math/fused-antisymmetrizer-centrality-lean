# Kernel-generation verification workspace

This is a Lake package within the same public proof repository and sole `main` branch. It contains the Conjecture 9.2 extension on Lean 4.37.0-rc1, mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 and TauCeti 91605393c18907b1fc127e1cd437538ba3767ebd. The root package retains the original 33 centrality/compression endpoints at Lean 4.36.0-rc2.

All ten additional endpoints have passed two independent translation reviews, native compilation and recursive standard-only axiom audits. The continuing coordinator has verified the final 43-endpoint graph, including FullKernelGeneration in the original scope. The full standalone replay and closed-wrapper checks have passed; the compiled archive retains both local closures. Use the root [replay instructions](../verification/WORKSPACE_REPLAY.md).

Canonical proof sources live under the root FusedCentrality directory. Same-repository symlinks expose them here. Twenty-four older suppliers are rechecked at these pins without changing their source bodies or mixing Lean binary versions. The selected 233-module TauCeti foundation closure has actual compiler evidence; all new mathematical connections are proved by the registered endpoints rather than assumed.

Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Native Step 5 remains deferred. LeftToSolve must separately register and accept the exact statement/proof in a supported environment; standalone verification does not claim that site status.
