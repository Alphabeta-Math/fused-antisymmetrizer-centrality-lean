#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
# Run lake update and lake exe cache get once in a fresh checkout first.
python3 scripts/build-hecke-foundations.py
lake build OwnerReuse.ParabolicOrbitTableClassification
lake env lean verification/HeckeFoundationAudit.lean
lake env lean verification/OwnerTableAudit.lean
lake env lean verification/SupplementaryParabolicAudit.lean
lake env lean verification/OwnerTensorConnection.lean
lake env lean verification/OwnerMackeyCoreAudit.lean
