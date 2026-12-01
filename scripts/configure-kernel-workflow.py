#!/usr/bin/env python3
"""Configure compiler inputs only; native CLI owns admission and proof credit."""
from pathlib import Path
import argparse, datetime, hashlib, json

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('phase', choices=['prepare-input', 'configure-workspace'])
args = parser.parse_args()
assert not (root / '.lean-workflow.lock').exists(), 'Stop the controller first.'
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
state_file = root / 'state.json'
state = read(state_file)
before_proved = dict(state['proved'])
receipt_file = root / 'evidence/kernel-centrality-connection/receipt.json'
receipt = read(receipt_file)
assert receipt['ok'] and not receipt['sourceBodiesChanged']
for entry in receipt['endpoints']:
    name = entry['id']
    assert entry['sourceSha256'] == state['proved'][name]
    assert sha(root / 'FusedCentrality' / (name + '.lean')) == state['proved'][name]
    assert sha(root / 'formalization-kernel/.lake/build/lib/lean/FusedCentrality' /
               (name + '.olean')) == entry['oleanSha256']
audit = read(root / 'evidence/kernel-foundations/axiom-audit-receipt.json')
assert audit['ok'] and len(audit['axioms']) == 11
for axioms in [*receipt['axioms'].values(), *audit['axioms'].values()]:
    assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}

if args.phase == 'prepare-input':
    archive = root / 'provenance/kernel-extension-input-before.json'
    if not archive.exists():
        archive.write_text(json.dumps(state['input'], indent=2) + '\n')
    state['input'] = read(root / 'docs/kernel-generation/workflow-input-draft.json')
else:
    additions = read(root / 'docs/kernel-generation/article-extension-decision.json')['items']
    ids = [item['id'] for item in additions]
    known = {item['id'] for item in state['plan']['items']}
    assert set(ids) <= known, 'Use native append-article-results before configuring.'
    assert not any(name in state['proved'] for name in ids), 'No kernel proof credit expected yet.'
    work = root / 'formalization-kernel'
    artifacts = work / '.lake/build/lib/lean'
    modules = {}
    for name in receipt['oldSourceIDs']:
        hashes = {}
        for suffix in ['olean', 'olean.private', 'olean.server', 'ir', 'ir.sig']:
            file = artifacts / 'FusedCentrality' / (name + '.' + suffix)
            if file.exists(): hashes[suffix] = sha(file)
        assert 'olean' in hashes
        modules[name] = {'sourceSha256': state['proved'][name], 'artifacts': hashes}
    state['input']['proofWorkspaces'] = {'kernel': {
        'directory': str(work), 'lean': 'leanprover/lean4:v4.37.0-rc1',
        'mathlib': '31ce06eaadf4a200c0e1407c5f10953cf606b8f8', 'items': ids,
        'imports': [
            'TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace',
            'TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split',
            'TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching',
            'TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule',
            'TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic',
            'TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization',
            'TauCeti.Combinatorics.Young.StandardTableau.Reading',
            'OwnerReuse.PreparedSuppliers',
            'OwnerReuse.ParabolicOrbitTableClassification'],
        'checkedSuppliers': {'directory': str(artifacts), 'modules': modules}}}
    for name in ids:
        link = work / 'FusedCentrality' / (name + '.lean')
        if not link.is_symlink():
            assert not link.exists()
            link.symlink_to('../../FusedCentrality/' + name + '.lean')

assert state['proved'] == before_proved
for filename, value in [(state_file, state),
                        (root / 'lean-workflow-input.json', state['input'])]:
    temporary = filename.with_suffix(filename.suffix + '.tmp')
    temporary.write_text(json.dumps(value, indent=2) + '\n')
    temporary.replace(filename)
record = {'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'phase': args.phase, 'connectionReceiptSha256': sha(receipt_file),
          'existingProofCreditUnchanged': True,
          'scope': 'Compiler/input configuration only; no translation/proof/graph acceptance.'}
(root / 'docs/kernel-generation' / (args.phase + '-receipt.json')).write_text(
    json.dumps(record, indent=2) + '\n')
print('Configured', args.phase, '; existing proof credit unchanged.')
