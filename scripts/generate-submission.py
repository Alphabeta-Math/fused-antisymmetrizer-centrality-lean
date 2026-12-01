#!/usr/bin/env python3
"""Prepare closed, source-scoped statement/proof candidates after native verification."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parents[1]
state = json.loads((root / 'state.json').read_text())
if (root / '.lean-workflow.lock').exists():
    raise SystemExit('Wait for the native controller to finish.')
if not state.get('proofGraph', {}).get('verified'):
    raise SystemExit('Native Step 4 verification is required.')
if any(item['id'] not in state['proved'] for item in state['plan']['items']):
    raise SystemExit('All planned proofs must be registered first.')
if state['input'].get('proofWorkspaces'):
    raise SystemExit('Bind the candidate to the main theorem’s pinned proof workspace.')
type_text = state['translations']['FullCentrality']['type']
module = state['input'].get('moduleRoot', 'Proofs')
header = (f'import {module}.FullCentrality\n\n'
          '-- Crampé–Poulain d’Andecy, arXiv:2001.11372v1, Conjecture 9.3.\n'
          '-- Credit: @Alphabeta-Math (Ian Xiao).\n'
          'set_option maxHeartbeats 2000000\n\n')
statement = header + 'namespace CP2001_11372\n\ntheorem centrality :\n' + type_text
statement += '\n  := @_root_.FullCentrality\n\nend CP2001_11372\n'
proof = header + 'namespace OMA\n\ntheorem solution :\n' + type_text
proof += '\n  := @_root_.FullCentrality\n\nend OMA\n\n#print axioms OMA.solution\n'
files = {'StatementCandidate.lean': statement, 'ProofCandidate.lean': proof}
for name, text in files.items():
    (root / 'submission' / name).write_text(text)
receipt = {
    'sourceConjecture': 'arXiv:2001.11372v1, Conjecture 9.3',
    'scope': 'Centrality at N+1 blocks; distinct from kernel-generation Conjecture 9.2.',
    'nativeEndpoint': 'FullCentrality',
    'nativeProofHash': state['proved']['FullCentrality'],
    'reviewedTypeSha256': hashlib.sha256(type_text.encode()).hexdigest(),
    'lean': state['input']['lean'], 'mathlib': state['input']['mathlib'],
    'candidateSourceHashes': {name: hashlib.sha256(text.encode()).hexdigest()
                              for name, text in files.items()},
    'status': 'Prepared from verified endpoint; compile both candidates before submission.',
    'siteAcceptance': 'Not claimed. Requires a source-scoped statement and supported dependency pins.'}
(root / 'submission' / 'manifest.json').write_text(json.dumps(receipt, indent=2) + '\n')
print('Generated closed statement and proof candidates; compilation is still required.')
