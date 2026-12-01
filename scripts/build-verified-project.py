#!/usr/bin/env python3
"""Replay the verified local import closure serially and bind Lake artifacts.

This is a standalone-package build, not a claim of native Step 5 closeout.
Install the pinned Lake dependencies and mathlib cache first.
"""
from pathlib import Path
import hashlib
import json
import subprocess

root = Path(__file__).resolve().parents[1]
state = json.loads((root / 'state.json').read_text())
if (root / '.lean-workflow.lock').exists():
    raise SystemExit('Wait for the native controller to finish.')
if not state.get('proofGraph', {}).get('verified'):
    raise SystemExit('Native Step 4 graph verification must finish first.')
if state['input'].get('proofWorkspaces'):
    raise SystemExit('Replay each configured proof workspace at its own pins.')
items = state['plan']['items']
if any(item['id'] not in state['proved'] for item in items):
    raise SystemExit('A planned endpoint is not registered proved.')
module_root = state['input'].get('moduleRoot', 'Proofs')
modules = []
for path in ['evidence/hecke-foundations/closure.json',
             'evidence/owner-mackey-core/compiled-closure.json']:
    modules += [record['module'] for record in json.loads((root / path).read_text())['modules']]
modules += ['MackeyDiagrams', 'OwnerReuse.ModuleTensorUniversalProperty', 'Supplementary.PermParabolic',
            'OwnerReuse.RegularDotLanguageConnection', 'OwnerReuse.PreparedSuppliers',
            'OwnerReuse.ParabolicOrbitTableClassification']
ordered = []
pending = list(items)
while pending:
    ready = [item for item in pending if all(dep in ordered for dep in item['deps'])]
    if not ready:
        raise SystemExit('Dependency cycle in saved plan.')
    for item in ready:
        ordered.append(item['id'])
        modules.append(f'{module_root}.{item["id"]}')
        pending.remove(item)
aggregate = root / f'{module_root}.lean'
aggregate.write_text('\n'.join(f'import {module_root}.{name}' for name in ordered) + '\n')
logs = root / 'evidence/replay-build'
logs.mkdir(exist_ok=True)
for module in dict.fromkeys(modules):
    print('Build', module, flush=True)
    result = subprocess.run(['lake', 'build', f'+{module}:elabArts'], cwd=root,
                            capture_output=True, text=True)
    (logs / f'{module}.log').write_text(result.stdout + result.stderr)
    if result.returncode:
        raise SystemExit(f'Build failed: {module}; see {logs / (module + ".log")}')
result = subprocess.run(['lake', 'build'], cwd=root, capture_output=True, text=True)
(logs / 'aggregate.log').write_text(result.stdout + result.stderr)
if result.returncode:
    raise SystemExit('Aggregate build failed; see evidence/replay-build/aggregate.log')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
records = []
for name in ordered:
    source = root / module_root / f'{name}.lean'
    artifact = root / '.lake/build/lib/lean' / module_root / f'{name}.olean'
    assert sha(source) == state['proved'][name], name
    records.append({'id': name, 'sourceSha256': sha(source), 'oleanSha256': sha(artifact)})
receipt = {'ok': True, 'lean': state['input']['lean'], 'mathlib': state['input']['mathlib'],
           'nativeStep5': 'Deferred; this receipt is only a standalone replay build.',
           'aggregateSha256': sha(aggregate), 'endpoints': records}
(logs / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print('Aggregate and', len(records), 'registered endpoints built successfully.', flush=True)
