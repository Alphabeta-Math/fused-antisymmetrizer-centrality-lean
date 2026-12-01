#!/usr/bin/env python3
"""Generate strict aliases of every completed native endpoint's reviewed type.

Using @Declaration keeps any accidentally generalized proof parameters explicit.
This check complements compilation and the standard-axiom audit.
"""
from pathlib import Path
import json

root = Path(__file__).resolve().parents[1]
state = json.loads((root / 'state.json').read_text())
if (root / '.lean-workflow.lock').exists():
    raise SystemExit('Stop the controller before binding the final audit inputs.')
if not state.get('proofGraph', {}).get('verified'):
    raise SystemExit('Native Step 4 graph verification is required first.')
if state['input'].get('proofWorkspaces'):
    raise SystemExit('Generate separate audits in each pinned proof workspace.')
items = state['plan']['items']
missing = [item['id'] for item in items if item['id'] not in state['proved']]
if missing:
    raise SystemExit('Unproved endpoints: ' + ', '.join(missing))
module = state['input'].get('moduleRoot', 'Proofs')
lines = [f'import {module}.{item["id"]}' for item in items]
lines += ['', 'set_option maxHeartbeats 2000000', 'set_option maxRecDepth 4096', '']
for item in items:
    name = item['id']
    statement = state['translations'].get(name) or state.get('proofStatements', {})[name]
    declaration = 'theorem' if item['kind'] == 'theorem' else 'noncomputable def'
    lines += [f'{declaration} ExactType_{name} :', statement['type'],
              f'  := @{name}', f'#print axioms ExactType_{name}', '']
path = root / 'verification/ExactEndpoints.lean'
path.write_text('\n'.join(lines))
print(f'Generated {len(items)} strict endpoint aliases in {path}')
