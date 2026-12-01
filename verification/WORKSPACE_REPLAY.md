# Full-project replay across Lean versions

The original centrality development uses Lean4.36. The kernel extension uses the
configured Lean4.37 package in formalization-kernel. Each source has one canonical
copy under FusedCentrality; the nested package exposes the needed files through
same-repository symlinks. Compatible copies of older suppliers have their own
source/type/compiler/axiom receipts.

After the native controller has finished Step4 and all planned endpoints have
proof credit and a verified graph, run:

```bash
python3 scripts/verify-workspaces.py
```

The script refuses active or incomplete runs. It checks registered source and
native artifact hashes, snapshots the compiler artifacts before Lake replay,
checks actual compiler versions and dependency source pins, builds each package
at its own version, and compiles strict aliases of every reviewed/authored type.
Each alias receives a recursive axiom audit permitting only propext,
Classical.choice and Quot.sound. It checks that input files and compatible
supplier artifacts remain unchanged and that no registered endpoint was omitted.

The receipt is evidence/workspace-verification/receipt.json. Native originals
are retained under the ignored .lake/workspace-verification directory for final
artifact packaging. An older supplier checked in both versions appears in both
workspace audit lists; the registered endpoint count counts it once. This is
standalone build/audit evidence, not native Step5 or new proof credit.

For a fresh clone, install the two pinned toolchains/dependency caches and use
`python3 scripts/verify-workspaces.py --fresh`. This mode still requires the
saved native proof credit, graph, matching source hashes and successful compiler
receipts. It rebuilds every selected endpoint and compatible supplier from its
source and performs all exact-type/axiom checks; original binary files are not
required. Saved within-repository workspace paths are resolved relative to the
clone location, so the historical state need not be edited for a new machine.

The full positive replay has passed for the current native-plus-kernel layout:
43 registered endpoints and 67 exact-type/recursive-axiom checks (33 native,
34 kernel, including 24 compatible reused suppliers). The old
single-workspace audit and archive retain their historical centrality scope.

After a successful replay, generate and audit the closed original-question
wrappers, then retain both local compiled closures with:

```bash
python3 scripts/prepare-kernel-submission.py
python3 scripts/archive-workspace-artifacts.py
```

The packager checks the replay-bound source, artifact, configuration and audit
hashes and follows actual local imports from Lake's interface metadata. It
retains the local sources and sidecars at both versions, original native artifact
snapshots, English manuscripts and replay evidence with a SHA256 manifest. The
archive overlays the matching public source checkout; external libraries and
Lean toolchains stay pinned separately. It does not claim native Step5. The successful replay and closed-wrapper receipts bind the inputs used for
final packaging. The archive receipt records its exact bytes and manifest.
