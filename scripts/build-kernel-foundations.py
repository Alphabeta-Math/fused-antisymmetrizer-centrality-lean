#!/usr/bin/env python3
"""Compile only the selected newer TauCeti closure, serially; bind real artifacts.

This is supplier investigation, not kernel-generation endpoint proof credit.
Run lake update first in formalization-kernel. No owner cache is modified.
"""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess
root=Path(__file__).resolve().parents[1]
work=root/'formalization-kernel'
pkg=work/'.lake/packages/TauCeti'
expected={'TauCeti':'91605393c18907b1fc127e1cd437538ba3767ebd',
          'mathlib':'31ce06eaadf4a200c0e1407c5f10953cf606b8f8'}
for name,rev in expected.items():
    actual=subprocess.check_output(['git','-C',str(work/'.lake/packages'/name),'rev-parse','HEAD'],text=True).strip()
    assert actual==rev,(name,actual)
    assert not subprocess.check_output(['git','-C',str(work/'.lake/packages'/name),
                                        'status','--porcelain','--untracked-files=no'],text=True)
selected=[
 'TauCeti.Algebra.TypeAHeckeAlgebra.CanonicalTrace',
 'TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split',
 'TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Branching',
 'TauCeti.Algebra.TypeAHeckeAlgebra.Young.PermutationModule',
 'TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo.Basic',
 'TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.Basic',
 'TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization',
 'TauCeti.Combinatorics.Young.StandardTableau.Reading']
def uncomment(text):
    out=[];i=0;depth=0;string=False
    while i<len(text):
        if depth:
            if text.startswith('/-',i):depth+=1;i+=2
            elif text.startswith('-/',i):depth-=1;i+=2
            else:
                if text[i]=='\n':out.append('\n')
                i+=1
        elif string:
            if text[i]=='\\':i+=2
            elif text[i]=='"':string=False;i+=1
            else:
                if text[i]=='\n':out.append('\n')
                i+=1
        elif text.startswith('/-',i):depth=1;i+=2
        elif text.startswith('--',i):
            i=text.find('\n',i)
            if i<0:break
        elif text[i]=='"':string=True;i+=1
        else:out.append(text[i]);i+=1
    return ''.join(out)
ordered=[];visiting=set();seen=set()
def visit(module):
    if module in seen:return
    if module in visiting:raise RuntimeError('Import cycle: '+module)
    visiting.add(module)
    source=pkg/(module.replace('.','/')+'.lean')
    text=uncomment(source.read_text())
    for line in text.splitlines():
        m=re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$',line)
        if m:
            for dep in m.group(1).split():
                if dep.startswith('TauCeti.'):visit(dep)
    visiting.remove(module);seen.add(module);ordered.append(module)
for module in selected:visit(module)
logs=root/'evidence/kernel-foundations';logs.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
(logs/'planned-closure.json').write_text(json.dumps({'selected':selected,'modules':ordered,'pins':expected},indent=2)+'\n')
print('Selected',len(selected),'entry modules;',len(ordered),'TauCeti modules in their exact import closure.',flush=True)
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_IMPORT_WORKERS='1')
for number,module in enumerate(ordered,1):
    print(f'[{number}/{len(ordered)}] {module}',flush=True)
    result=subprocess.run(['lake','build',f'+{module}:elabArts'],cwd=work,env=env,capture_output=True,text=True)
    (logs/(module+'.log')).write_text(result.stdout+result.stderr)
    if result.returncode:raise SystemExit('Failed: '+module+'; see its retained log.')
records=[]
for module in ordered:
    source=pkg/(module.replace('.','/')+'.lean')
    artifact=pkg/'.lake/build/lib/lean'/(module.replace('.','/')+'.olean')
    records.append({'module':module,'sourceSha256':sha(source),'oleanSha256':sha(artifact)})
receipt={'ok':True,'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'lean':'leanprover/lean4:v4.37.0-rc1','pins':expected,'selected':selected,'modules':records,
 'scope':'Selected supplier closure compiled; no new kernel-generation endpoint credit. Axiom/type audit is a separate required check.'}
(logs/'compile-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('Selected supplier closure compiled. No kernel theorem credit granted.',flush=True)
