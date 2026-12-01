#!/usr/bin/env python3
"""Generate and audit closed Conjecture 9.2 wrappers after full verification."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MAIN = 'FullKernelGeneration'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main():
    state_path = ROOT / 'state.json'
    state = json.loads(state_path.read_text())
    replay_path = ROOT / 'evidence/workspace-verification/receipt.json'
    if (ROOT / '.lean-workflow.lock').exists() or not state.get('proofGraph', {}).get('verified'):
        raise SystemExit('Finish native Step4 graph verification first.')
    if any(i['id'] not in state['proved'] for i in state['plan']['items']):
        raise SystemExit('Every planned endpoint must be proved.')
    if not replay_path.exists():
        raise SystemExit('Run the full per-workspace replay first.')
    replay = json.loads(replay_path.read_text())
    if not replay.get('ok') or sha(state_path) != replay['nativeStateSha256']:
        raise SystemExit('A successful replay bound to the current state is required.')
    if sha(ROOT / 'proof-graph.json') != replay['proofGraphSha256']:
        raise SystemExit('The verified graph changed after replay.')
    labels = [label for label, config in state['input'].get('proofWorkspaces', {}).items()
              if MAIN in config['items']]
    if len(labels) != 1:
        raise SystemExit('Expected one explicit kernel proof workspace.')
    label = labels[0]
    workspace = next(w for w in replay['workspaces'] if w['workspace'] == label)
    work = (ROOT / workspace['aggregate']).parent
    if sha(work / 'lake-manifest.json') != workspace['manifestSha256']:
        raise SystemExit('Verified dependency manifest changed.')
    module = state['input'].get('moduleRoot', 'FusedCentrality')
    source = ROOT / module / (MAIN + '.lean')
    if sha(source) != state['proved'][MAIN]:
        raise SystemExit('The verified main source changed.')
    type_text = state['translations'][MAIN]['type']
    output = ROOT / 'submission/kernel'
    evidence = ROOT / 'evidence/kernel-submission'
    output.mkdir(exist_ok=True)
    evidence.mkdir(exist_ok=True)
    header = (f'import {module}.{MAIN}\n\n'
              '-- Crampé–Poulain d’Andecy, arXiv:2001.11372v1, Conjecture 9.2.\n'
              '-- Credit: @Alphabeta-Math (Ian Xiao). Closed standalone candidate.\n'
              'set_option maxHeartbeats 2000000\n\n')
    records = []
    for filename, namespace, declaration in [
            ('StatementCandidate.lean', 'CP2001_11372', 'kernel_generation'),
            ('ProofCandidate.lean', 'OMA', 'solution')]:
        name = namespace + '.' + declaration
        candidate = output / filename
        candidate.write_text(header + f'namespace {namespace}\n\ntheorem {declaration} :\n' +
                             type_text + f'\n  := @_root_.{MAIN}\n\nend {namespace}\n\n' +
                             f'#print axioms {name}\n')
        artifact = evidence / (candidate.stem + '.olean')
        command = ['lake', 'env', 'lean', '-j1', '-R', str(ROOT), '-o', str(artifact), str(candidate)]
        result = subprocess.run(command, cwd=work,
                                env=dict(os.environ, LEAN_NUM_THREADS='1', LEAN_IMPORT_WORKERS='1'),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        log = evidence / (candidate.stem + '.log')
        log.write_text(result.stdout)
        matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout, re.S)
        found = {n: {v.strip() for v in values.split(',') if v.strip()} for n, values in matches}
        for n in re.findall(r"'([^']+)' does not depend on any axioms", result.stdout):
            found[n] = set()
        if result.returncode or name not in found or not found[name] <= ALLOWED:
            raise SystemExit('Candidate build/axiom audit failed; see ' + str(log.relative_to(ROOT)))
        records.append({'declaration': name, 'source': str(candidate.relative_to(ROOT)),
                        'sourceSha256': sha(candidate), 'olean': str(artifact.relative_to(ROOT)),
                        'oleanSha256': sha(artifact), 'command': command,
                        'exitCode': result.returncode, 'axioms': sorted(found[name]),
                        'log': str(log.relative_to(ROOT)), 'logSha256': sha(log)})
    if sha(state_path) != replay['nativeStateSha256'] or sha(source) != state['proved'][MAIN]:
        raise SystemExit('Verification inputs changed while preparing candidates.')
    manifest = {'ok': True, 'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
                'sourceConjecture': 'arXiv:2001.11372v1, Conjecture9.2',
                'scope': 'Original N>=2, every n>N, decreasing positive blocks; admitted complex q including +/-1 and C(q).',
                'nativeEndpoint': MAIN, 'nativeProofHash': state['proved'][MAIN],
                'reviewedTypeSha256': hashlib.sha256(type_text.encode()).hexdigest(),
                'nativeStateSha256': replay['nativeStateSha256'],
                'replayReceiptSha256': sha(replay_path), 'workspace': label,
                'lean': workspace['actualLean'], 'sourcePins': workspace['sourcePins'],
                'candidates': records,
                'siteAcceptance': 'Not claimed. Closed standalone wrappers are distinct from the site statement-review/checker process.'}
    (output / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    (evidence / 'receipt.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print('PASS: closed original-kernel statement/proof wrappers compiled and axiom-checked.')


if __name__ == '__main__':
    main()
