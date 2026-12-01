#!/usr/bin/env python3
"""Recheck only the existing proof closure needed in the newer kernel workspace."""
from pathlib import Path
import os,hashlib,json,re,subprocess,datetime,gzip,argparse
root=Path(__file__).resolve().parents[1];work=root/'formalization-kernel'
s=json.loads((root/'state.json').read_text());plan=json.loads((root/'evidence/kernel-foundations/centrality-connection-plan.json').read_text());ids=plan['unchangedOldSourceIDs']
modules=[r['module'] for r in json.loads((root/'evidence/owner-mackey-core/compiled-closure.json').read_text())['modules']]
modules+=['MackeyDiagrams','OwnerReuse.ModuleTensorUniversalProperty','Supplementary.PermParabolic','OwnerReuse.RegularDotLanguageConnection','OwnerReuse.PreparedSuppliers','OwnerReuse.ParabolicOrbitTableClassification']
modules+=['FusedCentrality.'+n for n in ids]
logs=root/'evidence/kernel-centrality-connection';logs.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_IMPORT_WORKERS='1');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
parser=argparse.ArgumentParser();parser.add_argument('--audit-only',action='store_true');args=parser.parse_args()
if args.audit_only:
    for module in modules:
        assert (work/'.lake/build/lib/lean'/(module.replace('.','/')+'.olean')).exists(),module
for number,module in enumerate([] if args.audit_only else modules,1):
    print(f'[{number}/{len(modules)}] {module}',flush=True)
    # Stream complete output: old-style module migration warnings can be huge.
    with gzip.open(logs/(module+'.log.gz'),'wb') as log:
        proc=subprocess.Popen(['lake','build','+'+module+':elabArts'],cwd=work,
                              env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        while chunk:=proc.stdout.read(65536):log.write(chunk)
        code=proc.wait()
    if code:raise SystemExit('Connection build failed: '+module)
lines=['import FusedCentrality.'+n for n in ids]+['','set_option maxHeartbeats 2000000','set_option maxRecDepth 4096','']
for n in ids:
    assert sha(root/'FusedCentrality'/(n+'.lean'))==s['proved'][n],n
    t=s['translations'].get(n) or s['proofStatements'][n]
    kind=next(i['kind'] for i in s['plan']['items'] if i['id']==n)
    declaration='theorem' if kind=='theorem' else 'noncomputable def'
    lines+=[declaration+' KernelConnection_'+n+' :',t['type'],'  := @'+n,'#print axioms KernelConnection_'+n,'']
audit=work/'CentralityConnectionAudit.lean';audit.write_text('\n'.join(lines));artifact=work/'.lake/build/lib/lean/CentralityConnectionAudit.olean'
r=subprocess.run(['lake','env','lean','-j1','-o',str(artifact),str(audit)],cwd=work,env=env,capture_output=True,text=True);out=r.stdout+r.stderr;(logs/'exact-type-axiom-audit.log').write_text(out)
if r.returncode:raise SystemExit('Exact old/new type connection failed; see retained audit log.')
axioms={}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out):
    n,a=m.groups();xs={x.strip() for x in a.split(',') if x.strip()};assert xs<={'propext','Classical.choice','Quot.sound'},(n,xs);axioms[n]=sorted(xs)
for m in re.finditer(r"'([^']+)' does not depend on any axioms",out):axioms[m.group(1)]=[]
assert len(axioms)==len(ids),(len(axioms),len(ids))
records=[]
for n in ids:
    f=work/'.lake/build/lib/lean/FusedCentrality'/(n+'.olean');records.append({'id':n,'sourceSha256':s['proved'][n],'oleanSha256':sha(f)})
receipt={'ok':True,'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lean':'leanprover/lean4:v4.37.0-rc1','mathlib':'31ce06eaadf4a200c0e1407c5f10953cf606b8f8','sourceBodiesChanged':False,'oldSourceIDs':ids,'endpoints':records,'exactAuditSourceSha256':sha(audit),'exactAuditOleanSha256':sha(artifact),'axioms':axioms,'scope':'Reverified source-level compression/centrality connection at the new kernel. No new kernel-generation endpoint proof credit.'};(logs/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print('PASS: exact unchanged24-proof source connection, standard axioms only.',flush=True)
