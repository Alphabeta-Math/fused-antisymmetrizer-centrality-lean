#!/usr/bin/env python3
"""Retain the replay-built local source/artifact closure with SHA256 manifest."""
from pathlib import Path
import gzip
import hashlib
import io
import json
import tarfile

root = Path(__file__).resolve().parents[1]
audit = json.loads((root / 'evidence/final-audit/receipt.json').read_text())
assert audit['ok']
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(root / 'state.json') == audit['nativeStateSha256']
assert sha(root / 'proof-graph.json') == audit['proofGraphSha256']
files = set()
for folder in ['FusedCentrality', 'OwnerReuse', 'Supplementary', 'vendor/mackey-core']:
    for source in (root / folder).rglob('*.lean'):
        files.add(source)
        relative = source.relative_to(root)
        if folder == 'vendor/mackey-core':
            relative = source.relative_to(root / folder)
        base = root / '.lake/build/lib/lean' / relative.with_suffix('')
        assert base.with_suffix('.olean').exists(), str(base)
        for suffix in ['.olean', '.ilean', '.olean.private', '.olean.server', '.trace']:
            artifact = Path(str(base) + suffix)
            if artifact.exists():
                files.add(artifact)
files.add(root / 'FusedCentrality.lean')
for relative in ['verification/ExactEndpoints.lean', 'submission/StatementCandidate.lean',
                 'submission/ProofCandidate.lean', 'lean-toolchain', 'lakefile.toml',
                 'lake-manifest.json', 'state.json', 'proof-graph.json']:
    files.add(root / relative)
for suffix in ['.olean', '.ilean', '.olean.private', '.olean.server']:
    artifact = root / '.lake/build/lib/lean' / ('FusedCentrality' + suffix)
    if artifact.exists():
        files.add(artifact)
for folder in ['evidence/final-audit', 'evidence/replay-build']:
    files.update(p for p in (root / folder).rglob('*') if p.is_file())
records = [{'path': str(p.relative_to(root)), 'sha256': sha(p), 'bytes': p.stat().st_size}
           for p in sorted(files)]
manifest = {'ok': True, 'lean': audit['lean'], 'mathlib': audit['mathlib'],
            'purpose': 'Current local source and replay-built artifacts; dependencies pinned separately.',
            'files': records}
payload = (json.dumps(manifest, indent=2) + '\n').encode()
output = root / 'evidence/verified-local-closure.tar.gz'
with output.open('wb') as raw, gzip.GzipFile(fileobj=raw, mode='wb', mtime=0) as compressed:
    with tarfile.open(fileobj=compressed, mode='w') as archive:
        for p in sorted(files):
            info = archive.gettarinfo(str(p), arcname=str(p.relative_to(root)))
            info.mtime = 0
            info.uid = info.gid = 0
            info.uname = info.gname = ''
            with p.open('rb') as content:
                archive.addfile(info, content)
        info = tarfile.TarInfo('MANIFEST.json')
        info.size = len(payload)
        archive.addfile(info, io.BytesIO(payload))
(root / 'evidence/verified-local-closure.json').write_text(json.dumps({
    'archive': output.name, 'sha256': sha(output), 'bytes': output.stat().st_size,
    'files': len(records), 'manifestSha256': hashlib.sha256(payload).hexdigest(),
    'auditReceiptSha256': sha(root / 'evidence/final-audit/receipt.json')}, indent=2) + '\n')
print('Archived', len(records), 'files;', output.stat().st_size, 'bytes.')
