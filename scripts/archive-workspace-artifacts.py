#!/usr/bin/env python3
"""Archive both replay-verified local closures; external libraries stay pinned."""
from pathlib import Path
import gzip
import hashlib
import io
import json
import tarfile

ROOT = Path(__file__).resolve().parents[1]
SIDECARS = ['olean', 'ilean', 'olean.private', 'olean.server', 'ir', 'ir.sig', 'trace']


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main():
    receipt_file = ROOT / 'evidence/workspace-verification/receipt.json'
    if (ROOT / '.lean-workflow.lock').exists() or not receipt_file.exists():
        raise SystemExit('Finish native Step4 and the full per-workspace replay first.')
    receipt = json.loads(receipt_file.read_text())
    if not receipt.get('ok'):
        raise SystemExit('A successful per-workspace replay receipt is required.')
    for name, key in [('state.json', 'nativeStateSha256'), ('proof-graph.json', 'proofGraphSha256')]:
        if sha(ROOT / name) != receipt[key]:
            raise SystemExit('Replay inputs changed: ' + name)
    files = set()

    def add(path):
        path = path.resolve(strict=True)
        path.relative_to(ROOT)
        if not path.is_file():
            raise RuntimeError('Expected a file: ' + str(path))
        files.add(path)

    modules = []
    external = {}
    for workspace in receipt['workspaces']:
        label = workspace['workspace']
        aggregate = ROOT / workspace['aggregate']
        work = aggregate.parent
        for path, key in [(aggregate, 'aggregateSha256'),
                          (ROOT / workspace['audit'], 'auditSha256'),
                          (work / 'lake-manifest.json', 'manifestSha256'),
                          (work / 'lakefile.toml', 'lakefileSha256'),
                          (work / 'lean-toolchain', 'toolchainSha256')]:
            if sha(path) != workspace[key]:
                raise SystemExit('Verified workspace input changed: ' + str(path))
            add(path)
        audit_binary = ROOT / 'evidence/workspace-verification' / label / 'ExactEndpoints.olean'
        if sha(audit_binary) != workspace['auditOleanSha256']:
            raise SystemExit('Exact-type audit artifact changed: ' + label)
        add(audit_binary)
        entries = [e for e in receipt['endpoints'] if e['workspace'] == label]
        for entry in entries:
            source = ROOT / 'FusedCentrality' / (entry['id'] + '.lean')
            if sha(source) != entry['sourceSha256'] or sha(ROOT / entry['olean']) != entry['oleanSha256']:
                raise SystemExit('Verified endpoint changed: ' + entry['id'])
        queue = [aggregate.stem] + ['FusedCentrality.' + e['id'] for e in entries]
        seen = set()
        external[label] = set()
        binary_root = work / '.lake/build/lib/lean'
        while queue:
            module = queue.pop()
            if module in seen:
                continue
            seen.add(module)
            relative = Path(*module.split('.'))
            base = binary_root / relative
            olean = Path(str(base) + '.olean')
            candidates = [work / relative.with_suffix('.lean'),
                          work / 'vendor/mackey-core' / relative.with_suffix('.lean')]
            source = next((p for p in candidates if p.is_file()), None)
            if not olean.exists():
                if source is not None:
                    raise SystemExit('Local compiled artifact is missing: ' + module)
                external[label].add(module)
                continue
            if source is None:
                raise SystemExit('Local compiled module has no retained source: ' + module)
            interface = Path(str(base) + '.ilean')
            metadata = json.loads(interface.read_text())
            if metadata['module'] != module:
                raise SystemExit('Interface module mismatch: ' + module)
            imports = [i if isinstance(i, str) else i[0] for i in metadata['directImports']]
            queue.extend(imports)
            add(source)
            for suffix in SIDECARS:
                artifact = Path(str(base) + '.' + suffix)
                if artifact.exists():
                    add(artifact)
            modules.append({'workspace': label, 'module': module,
                            'source': str(source.resolve().relative_to(ROOT)),
                            'sourceSha256': sha(source),
                            'olean': str(olean.relative_to(ROOT)),
                            'oleanSha256': sha(olean), 'directImports': imports})
    for entry in receipt.get('originalNativeArtifacts', []):
        path = ROOT / entry['path']
        if sha(path) != entry['sha256']:
            raise SystemExit('Original native snapshot changed: ' + entry['path'])
        add(path)
    candidates = ROOT / 'evidence/kernel-submission/receipt.json'
    if not candidates.exists():
        raise SystemExit('Prepare and audit the closed kernel submission wrappers first.')
    submission = json.loads(candidates.read_text())
    if not (submission.get('ok') and submission['nativeStateSha256'] == receipt['nativeStateSha256']
            and submission['replayReceiptSha256'] == sha(receipt_file)):
        raise SystemExit('Kernel submission wrappers are not bound to this replay.')
    for entry in submission['candidates']:
        if sha(ROOT / entry['source']) != entry['sourceSha256'] or sha(ROOT / entry['olean']) != entry['oleanSha256']:
            raise SystemExit('Closed kernel wrapper changed: ' + entry['declaration'])
    for directory in ['evidence/workspace-verification', 'english', 'verification/workspaces',
                      'submission/kernel', 'evidence/kernel-submission']:
        for path in (ROOT / directory).rglob('*'):
            if path.is_file() and (directory != 'english' or path.suffix in {'.tex', '.pdf'}):
                add(path)
    for name in ['state.json', 'proof-graph.json', 'EXTERNAL_PROOFS.md', 'DEPENDENCIES.md',
                 'README.md', 'PROJECT.md', 'LICENSE', 'NOTICE', 'OWNER-DIRECTION.md',
                 'verification/ENGLISH_LEAN_MAP.md', 'verification/ORIGINAL_QUESTION.md',
                 'verification/WORKSPACE_REPLAY.md', 'verification/KERNEL_COMPLETION.md',
                 'docs/kernel-generation/english-receipt.json']:
        add(ROOT / name)
    for path in (ROOT / 'scripts').glob('*'):
        if path.is_file():
            add(path)
    records = [{'path': str(p.relative_to(ROOT)), 'sha256': sha(p), 'bytes': p.stat().st_size}
               for p in sorted(files)]
    manifest = {'ok': True, 'purpose': 'Replay-verified local source/artifact closures at both Lean versions. '
                'Extract into the matching public source checkout; external libraries and toolchains remain pinned separately.',
                'replayReceiptSha256': sha(receipt_file), 'endpointCount': receipt['endpointCount'],
                'workspaces': receipt['workspaces'], 'modules': modules,
                'externalImports': {k: sorted(v) for k, v in external.items()}, 'files': records}
    payload = (json.dumps(manifest, indent=2) + '\n').encode()
    output = ROOT / 'evidence/kernel-verified-local-closure.tar.gz'
    temporary = output.with_suffix('.tmp')
    try:
        with temporary.open('wb') as raw, gzip.GzipFile(fileobj=raw, mode='wb', mtime=0, filename='') as compressed:
            with tarfile.open(fileobj=compressed, mode='w') as archive:
                for record in records:
                    path = ROOT / record['path']
                    if sha(path) != record['sha256']:
                        raise RuntimeError('Archive input changed: ' + record['path'])
                    info = archive.gettarinfo(str(path), arcname=record['path'])
                    info.mtime = info.uid = info.gid = 0
                    info.uname = info.gname = ''
                    with path.open('rb') as content:
                        archive.addfile(info, content)
                info = tarfile.TarInfo('MANIFEST.json')
                info.size = len(payload)
                archive.addfile(info, io.BytesIO(payload))
        if (ROOT / '.lean-workflow.lock').exists() or sha(receipt_file) != manifest['replayReceiptSha256']:
            raise RuntimeError('Verification state changed during packaging.')
        temporary.replace(output)
    finally:
        temporary.unlink(missing_ok=True)
    (ROOT / 'evidence/kernel-verified-local-closure.json').write_text(json.dumps({
        'ok': True, 'archive': output.name, 'sha256': sha(output), 'bytes': output.stat().st_size,
        'files': len(records), 'modules': len(modules), 'endpointCount': receipt['endpointCount'],
        'manifestSha256': hashlib.sha256(payload).hexdigest(),
        'replayReceiptSha256': manifest['replayReceiptSha256']}, indent=2) + '\n')
    print(f'Archived {len(modules)} local module/version pairs and {len(records)} files.')


if __name__ == '__main__':
    main()
