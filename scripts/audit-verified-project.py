#!/usr/bin/env python3
"""Compile exact endpoint aliases and closed submission candidates; audit axioms."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parents[1]
state = json.loads((root / 'state.json').read_text())
if (root / '.lean-workflow.lock').exists() or not state.get('proofGraph', {}).get('verified'):
    raise SystemExit('Finish native Step 4 before final audit.')
replay = json.loads((root / 'evidence/replay-build/receipt.json').read_text())
if not replay['ok'] or len(replay['endpoints']) != len(state['plan']['items']):
    raise SystemExit('Successful complete replay build required.')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for item in replay['endpoints']:
    name = item['id']
    assert sha(root / 'FusedCentrality' / (name + '.lean')) == item['sourceSha256']
    assert sha(root / '.lake/build/lib/lean/FusedCentrality' / (name + '.olean')) == item['oleanSha256']
for script in ['generate-exact-endpoint-audit.py', 'generate-submission.py']:
    subprocess.run(['python3', str(root / 'scripts' / script)], cwd=root, check=True)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
records = []
output = root / 'evidence/final-audit'
output.mkdir(exist_ok=True)
for relative, expected in [
    ('verification/ExactEndpoints.lean', ['ExactType_' + i['id'] for i in state['plan']['items']]),
    ('submission/StatementCandidate.lean', []),
    ('submission/ProofCandidate.lean', ['OMA.solution'])]:
    source = root / relative
    artifact = output / (source.stem + '.olean')
    command = ['lake', 'env', 'lean', '-o', str(artifact), str(source)]
    print('Audit', relative, flush=True)
    result = subprocess.run(command, cwd=root, capture_output=True, text=True)
    log = result.stdout + result.stderr
    (output / (source.stem + '.log')).write_text(log)
    if result.returncode:
        raise SystemExit('Audit compilation failed: ' + relative)
    audits = {}
    for match in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        name, names = match.groups()
        axioms = {n.strip() for n in names.split(',') if n.strip()}
        if not axioms <= allowed:
            raise SystemExit('Disallowed axioms for ' + name + ': ' + repr(axioms))
        audits[name] = sorted(axioms)
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", log):
        audits[match.group(1)] = []
    missing = set(expected) - set(audits)
    if missing:
        raise SystemExit('Missing axiom output: ' + repr(missing))
    records.append({'source': relative, 'sourceSha256': sha(source),
                    'olean': str(artifact.relative_to(root)), 'oleanSha256': sha(artifact),
                    'exitCode': result.returncode, 'command': command,
                    'axioms': audits})
receipt = {'ok': True, 'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
           'lean': state['input']['lean'], 'mathlib': state['input']['mathlib'],
           'nativeStateSha256': sha(root / 'state.json'),
           'proofGraphSha256': sha(root / 'proof-graph.json'),
           'replayReceiptSha256': sha(root / 'evidence/replay-build/receipt.json'),
           'endpointCount': len(state['plan']['items']), 'checks': records}
(output / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
manifest = json.loads((root / 'submission/manifest.json').read_text())
manifest['status'] = 'Both closed candidates compiled; OMA.solution has only standard axioms.'
manifest['auditReceipt'] = '../evidence/final-audit/receipt.json'
(root / 'submission/manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print('All exact types and candidates passed; only standard axioms.', flush=True)
