# Centrality of fused antisymmetrizers by parabolic Mackey compression

The complete English proof of **Crampé–Poulain d’Andecy Conjecture 9.3** is available as [PDF](english/fused-antisymmetrizer-centrality.pdf) and [LaTeX](english/fused-antisymmetrizer-centrality.tex). It proves centrality of the fused antisymmetrizer on exactly N+1 blocks, for arbitrary positive block sizes and every commutative coefficient ring where q and the block Poincaré denominator are units. No ambient semisimplicity is assumed.

Ian Xiao’s induction/restriction strings, eligible dots, parabolic Mackey resolution and evaluated curls organize the proof. The Hecke relative norm and collision calculation establish `e Z e = (∏ [kᵢ]q²) X`. The manuscript proves the Hecke identities and the algebra-inverse lift connection explicitly.

**Native Lean Steps 2–4 are complete. All 33 endpoints are compiled and the continuing coordinator has verified their actual proof connections.** The pins are Lean **4.36.0-rc2**, mathlib `048fffa1dbcd080d3058fab41d8c188168595c22`, and Tau Ceti `b2350004c40546f72a9ed4f47921b94b9517174e`. Only `propext`, `Classical.choice` and `Quot.sound` occur in the proof audits. The owner’s existing tensor, parabolic orbit-table and diagram proofs are actually applied; see [reuse evidence](verification/OWNER_PROOF_REUSE.md) and [verification](verification/README.md).

The [source/status dossier](sources/open-status-check.md) records the 2026 paper still stating centrality as conjectural and the live catalogue checks. This result concerns **centrality, Conjecture 9.3**. It does not settle the separate **kernel-generation Conjecture 9.2** summarized by the existing catalogue entry. [Submission files](submission/README.md) prepare a separate source-scoped statement; no site acceptance or PR is claimed.

A harmless normalization wording correction in the source’s proof of Proposition 9.5(1) is recorded in [sources/README.md](sources/README.md).

The original LeftToSolve question is **Conjecture 9.2 (kernel generation)** and remains the active objective. This repository currently verifies the separate centrality result. At the owner's direction, **no LeftToSolve PR will be filed until the original question is fully resolved**. [Current scope and hold](docs/kernel-generation/status.json).

The [combined 12-page English proof](english/fused-antisymmetrizer-kernel-and-centrality.pdf), with [LaTeX](english/fused-antisymmetrizer-kernel-and-centrality.tex), now proves the original kernel-generation Conjecture 9.2 in its full source scope and the centrality result. Two independent [manuscript reviews](docs/kernel-generation/english-receipt.json) accepted it. **Kernel-generation Lean verification is still pending; the 33 existing compiled endpoints certify the centrality/compression part. The PR remains withheld.**

## Main files

- [English PDF](english/fused-antisymmetrizer-centrality.pdf) and [LaTeX](english/fused-antisymmetrizer-centrality.tex), with a precise abstract and typed string diagrams.
- [Main Lean theorem](FusedCentrality/FullCentrality.lean), [exact compression](FusedCentrality/ExactParabolicCompression.lean) and [central relative norm](FusedCentrality/CentralRelativeNorm.lean).
- [Verification and replay commands](verification/README.md), including the exact-type and built-artifact audits.
- [Complete English–Lean map](verification/ENGLISH_LEAN_MAP.md), [planned dependency graph](DEPENDENCIES.md), [verified actual proof graph](proof-graph.json) and [statement inventory](PROJECT.md).
- [Closed statement and proof candidates](submission/README.md) and [draft PR body](submission/PR_BODY.md).

```mermaid
graph TD
  Owner["Owner parabolic orbit-table proof"] --> Collision["Collision cancellation"]
  Collision --> Compression["Exact parabolic compression"]
  Inverse["Algebra-inverse lift connection"] --> Compression
  Weighted["Weighted transversal count"] --> Compression
  Norm["Central Hecke relative norm"] --> Central["Fused antisymmetrizer is central"]
  Compression --> Central
```

## Build

In a fresh checkout with elan installed:

```sh
lake update
lake exe cache get
python3 scripts/build-verified-project.py
python3 scripts/audit-verified-project.py
```

The serial replay builds the necessary import closure, all 33 endpoint modules and the aggregate library. Both it and the final exact-type/axiom audit have passed; [receipts and artifacts](verification/README.md) are included. Native Step 5 remains explicitly deferred because the requested native scope was Steps 2–4.

Existing Lean proofs from mathlib, Tau Ceti and the owner's repositories are itemized in the [current supplier ledger](EXTERNAL_PROOFS.md), with exact provenance and actual uses.
