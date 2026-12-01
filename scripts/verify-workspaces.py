#!/usr/bin/env python3
"""Replay and audit every native-verified endpoint at its assigned Lean pins.

This deliberately refuses an active or incomplete native workflow. It supplies
standalone replay evidence, not native Step 5 or additional proof credit.
"""
from pathlib import Path
import argparse
import datetime
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SUFFIXES = ['olean', 'olean.private', 'olean.server', 'ir', 'ir.sig']


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def axioms(log, expected):
    found = {}
    for name, names in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        names = {n.strip() for n in names.split(',') if n.strip()}
        if not names <= ALLOWED:
            raise RuntimeError(f'Disallowed axioms for {name}: {sorted(names)}')
        found[name] = sorted(names)
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        found[name] = []
    if 'error:' in log or not set(expected) <= found.keys():
        raise RuntimeError('Missing or invalid recursive axiom audit output.')
    return {name: found[name] for name in expected}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh', action='store_true',
                        help='Rebuild from registered sources without requiring original native binaries.')
    args = parser.parse_args()
    state_file = ROOT / 'state.json'
    state = json.loads(state_file.read_text())
    graph_file = ROOT / 'proof-graph.json'
    graph = json.loads(graph_file.read_text())
    if (ROOT / '.lean-workflow.lock').exists():
        raise SystemExit('Wait for the native controller and active calls to finish.')
    if not state.get('proofGraph', {}).get('verified') or graph != state['proofGraph']:
        raise SystemExit('Native Step 4 graph verification must finish first.')
    items = state['plan']['items']
    ids = [item['id'] for item in items]
    if len(set(ids)) != len(ids) or any(n not in state['proved'] for n in ids):
        raise SystemExit('Every planned endpoint must have registered native proof credit.')
    module = state['input'].get('moduleRoot', 'Proofs')
    recorded_root = Path(state['input']['directory'])

    def local_path(recorded):
        try:
            return ROOT / Path(recorded).relative_to(recorded_root)
        except ValueError:
            raise SystemExit('Workspace path is outside the recorded repository: ' + str(recorded))

    initial = {state_file: sha(state_file), graph_file: sha(graph_file)}
    for name in ids:
        source = ROOT / module / (name + '.lean')
        initial[source] = sha(source)
        if initial[source] != state['proved'][name]:
            raise SystemExit('Registered source changed: ' + name)

    groups = {'native': {'directory': str(recorded_root), 'lean': state['input']['lean'],
                         'mathlib': state['input']['mathlib']}}
    configured = state['input'].get('proofWorkspaces', {})
    if 'native' in configured:
        raise SystemExit('The native workspace label is reserved by this replay script.')
    groups.update(configured)
    assigned = {name: 'native' for name in ids}
    seen = set()
    for label, config in configured.items():
        for name in config['items']:
            if name not in assigned or name in seen:
                raise SystemExit('Invalid workspace assignment: ' + name)
            assigned[name] = label
            seen.add(name)
    ordered = []
    while len(ordered) != len(items):
        ready = [i['id'] for i in items if i['id'] not in ordered and
                 all(n in ordered for n in i['deps'])]
        if not ready:
            raise SystemExit('Dependency cycle or missing planned supplier.')
        ordered.extend(ready)

    output = ROOT / 'evidence/workspace-verification'
    output.mkdir(exist_ok=True)
    snapshot = ROOT / '.lake/workspace-verification/native-artifacts'
    native_snapshots = []
    for name in ordered:
        label = assigned[name]
        base = ROOT / ('.lake/build/lib/lean' if label == 'native' else
                       f'.lake/lean-workflow-workspaces/{label}') / module / name
        receipt = json.loads((ROOT / 'evidence' / (name + '-compile.json')).read_text())
        if not (receipt.get('ok') and receipt['source_sha256'] == initial[ROOT / module / (name + '.lean')]
                and receipt['build']['code'] == 0 and receipt['axioms']['code'] == 0):
            raise SystemExit('Missing successful native compiler receipt: ' + name)
        axioms(receipt['axioms']['output'], [name])
        if args.fresh:
            continue
        if sha(Path(str(base) + '.olean')) != receipt['olean_sha256']:
            raise SystemExit('Native artifact changed before replay: ' + name)
        for suffix in SUFFIXES:
            source = Path(str(base) + '.' + suffix)
            if source.exists():
                target = snapshot / label / module / (name + '.' + suffix)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target)
                native_snapshots.append({'path': str(target.relative_to(ROOT)), 'sha256': sha(target)})

    def run(command, work, log):
        env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_IMPORT_WORKERS='1')
        with gzip.open(log, 'wb') as stream:
            process = subprocess.Popen(command, cwd=work, env=env, stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT)
            while chunk := process.stdout.read(65536):
                stream.write(chunk)
            code = process.wait()
        if code:
            raise SystemExit('Replay/audit failed; see ' + str(log.relative_to(ROOT)))

    records = []
    workspace_records = []
    for label, config in groups.items():
        work = local_path(config['directory'])
        work.relative_to(ROOT)
        if (work / 'lean-toolchain').read_text().strip() != config['lean']:
            raise SystemExit('Toolchain mismatch: ' + label)
        manifest = json.loads((work / 'lake-manifest.json').read_text())
        if not any(p['name'] == 'mathlib' and p.get('rev') == config['mathlib']
                   for p in manifest['packages']):
            raise SystemExit('Mathlib pin mismatch: ' + label)
        actual_lean = subprocess.check_output(['lake', 'env', 'lean', '--version'],
                                             cwd=work, text=True).strip()
        if 'version ' + config['lean'].split(':v', 1)[1] + ',' not in actual_lean:
            raise SystemExit('Actual compiler version mismatch: ' + label)
        source_pins = {}
        for package in manifest['packages']:
            if package['name'] not in {'mathlib', 'TauCeti'}:
                continue
            directory = work / manifest.get('packagesDir', '.lake/packages') / package['name']
            revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=directory,
                                               text=True).strip()
            dirty = subprocess.check_output(['git', 'status', '--porcelain', '--untracked-files=no'],
                                            cwd=directory, text=True)
            if revision != package['rev'] or dirty:
                raise SystemExit('Dependency source pin changed: ' + package['name'])
            source_pins[package['name']] = revision
        wanted = {name for name in ids if assigned[name] == label}
        checked = config.get('checkedSuppliers', {})
        wanted.update(checked.get('modules', {}))
        if not wanted <= set(ids):
            raise SystemExit('Unknown checked supplier in ' + label)
        for name, entry in checked.get('modules', {}).items():
            if entry['sourceSha256'] != state['proved'][name]:
                raise SystemExit('Checked supplier source mismatch: ' + name)
            if args.fresh:
                continue
            for suffix, expected in entry['artifacts'].items():
                archive = local_path(checked['directory']) / module / (name + '.' + suffix)
                if sha(archive) != expected:
                    raise SystemExit('Checked supplier artifact mismatch: ' + name)
        if label != 'native':
            for name in wanted:
                link = work / module / (name + '.lean')
                source = ROOT / module / (name + '.lean')
                if not link.exists():
                    link.parent.mkdir(parents=True, exist_ok=True)
                    link.symlink_to(os.path.relpath(source, link.parent))
                if link.resolve() != source.resolve():
                    raise SystemExit('Unexpected alternative source: ' + str(link))
        aggregate_name = module if label == 'native' else 'KernelGeneration'
        if label != 'native' and len(configured) != 1:
            raise SystemExit('Configure distinct aggregate targets before replaying multiple alternatives.')
        group_order = [name for name in ordered if name in wanted]
        aggregate = work / (aggregate_name + '.lean')
        aggregate.write_text(''.join(f'import {module}.{name}\n' for name in ordered
                                     if assigned[name] == label))
        logs = output / label
        logs.mkdir(exist_ok=True)
        for name in group_order:
            print(f'Replay {label}: {name}', flush=True)
            run(['lake', '--log-level=error', 'build', f'+{module}.{name}:elabArts'],
                work, logs / (name + '.build.log.gz'))
        run(['lake', '--log-level=error', 'build'], work, logs / 'aggregate.log.gz')
        audit = ROOT / 'verification/workspaces' / (label + '.lean')
        audit.parent.mkdir(parents=True, exist_ok=True)
        lines = [f'import {module}.{name}' for name in group_order]
        lines += ['', 'set_option maxHeartbeats 2000000', 'set_option maxRecDepth 4096', '']
        for name in group_order:
            item = next(i for i in items if i['id'] == name)
            statement = state['translations'].get(name) or state['proofStatements'][name]
            declaration = 'theorem' if item['kind'] == 'theorem' else 'noncomputable def'
            lines += [f'{declaration} WorkspaceExact_{name} :', statement['type'],
                      f'  := @{name}', f'#print axioms WorkspaceExact_{name}', '']
        audit.write_text('\n'.join(lines))
        artifact = logs / 'ExactEndpoints.olean'
        command = ['lake', 'env', 'lean', '-j1', '-R', str(ROOT), '-o', str(artifact), str(audit)]
        run(command, work, logs / 'exact-types-axioms.log.gz')
        with gzip.open(logs / 'exact-types-axioms.log.gz', 'rt') as stream:
            audited = axioms(stream.read(), ['WorkspaceExact_' + n for n in group_order])
        for name in group_order:
            olean = work / '.lake/build/lib/lean' / module / (name + '.olean')
            records.append({'id': name, 'workspace': label, 'registeredHere': assigned[name] == label,
                            'sourceSha256': state['proved'][name],
                            'olean': str(olean.relative_to(ROOT)), 'oleanSha256': sha(olean),
                            'axioms': audited['WorkspaceExact_' + name]})
        workspace_records.append({'workspace': label, 'lean': config['lean'], 'mathlib': config['mathlib'],
                                  'actualLean': actual_lean, 'sourcePins': source_pins,
                                  'manifestSha256': sha(work / 'lake-manifest.json'),
                                  'lakefileSha256': sha(work / 'lakefile.toml'),
                                  'toolchainSha256': sha(work / 'lean-toolchain'),
                                  'aggregate': str(aggregate.relative_to(ROOT)),
                                  'aggregateSha256': sha(aggregate), 'audit': str(audit.relative_to(ROOT)),
                                  'auditSha256': sha(audit), 'auditOleanSha256': sha(artifact),
                                  'auditCommand': command})
    for path, expected in initial.items():
        if sha(path) != expected:
            raise SystemExit('Verification inputs changed during replay: ' + str(path))
    for config in ([] if args.fresh else configured.values()):
        checked = config.get('checkedSuppliers', {})
        for name, entry in checked.get('modules', {}).items():
            for suffix, expected in entry['artifacts'].items():
                artifact = local_path(checked['directory']) / module / (name + '.' + suffix)
                if sha(artifact) != expected:
                    raise SystemExit('Checked supplier rebuilt: reconnect ' + name +
                                     ' and rerun native graph verification before final packaging.')
    if {r['id'] for r in records if r['registeredHere']} != set(ids):
        raise SystemExit('Replay omitted a registered endpoint.')
    receipt = {'ok': True, 'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
               'freshSourceReplay': args.fresh,
               'nativeStep5': 'Deferred; this is per-workspace standalone replay and audit evidence.',
               'nativeStateSha256': initial[state_file], 'proofGraphSha256': initial[graph_file],
               'endpointCount': len(ids), 'workspaces': workspace_records,
               'endpoints': records, 'originalNativeArtifacts': native_snapshots}
    (output / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(f'PASS: {len(ids)} registered endpoints replayed and exactly audited at their own pins.')


if __name__ == '__main__':
    main()
