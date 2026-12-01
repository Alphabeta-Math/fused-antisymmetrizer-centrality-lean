#!/usr/bin/env python3
"""Compile only missing Tau Ceti Hecke closure; never rebuild existing suppliers."""
from pathlib import Path
import subprocess, json, hashlib, datetime
root=Path(__file__).resolve().parents[1]
p=root/'.lake/packages/TauCeti'
targets=['TauCeti.Algebra.TypeAHeckeAlgebra.Basis','TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization','TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule']
seen=set(); order=[]
def visit(n):
 if n in seen:return
 seen.add(n)
 f=p/(n.replace('.','/')+'.lean')
 for l in f.read_text().splitlines():
  a=l.strip().split()
  if not a:continue
  deps=a[2:] if a[:2]==['public','import'] else a[1:] if a[0]=='import' else []
  for d in deps:
   if d.startswith('TauCeti.'):visit(d)
 order.append(n)
for n in targets:visit(n)
e=root/'evidence/hecke-foundations'; e.mkdir(exist_ok=True)
records=[]
for n in order:
 rel=Path(n.replace('.','/')); src=p/rel.with_suffix('.lean');out=p/'.lake/build/lib/lean'/rel.with_suffix('.olean')
 if not out.exists():
  out.parent.mkdir(parents=True,exist_ok=True)
  print('compile',n,flush=True)
  r=subprocess.run(['lake','env','lean','--root='+str((p/'TauCeti').resolve().parent),'-o',str(out),'-i',str(out.with_suffix('.ilean')),str(src)],cwd=root,capture_output=True,text=True)
  (e/(n+'.log')).write_text(r.stdout+r.stderr)
  if r.returncode:raise SystemExit('FAILED '+n+' '+str(e/(n+'.log')))
 records.append({'module':n,'sourceSha256':hashlib.sha256(src.read_bytes()).hexdigest(),'oleanSha256':hashlib.sha256(out.read_bytes()).hexdigest()})
(e/'closure.json').write_text(json.dumps({'lean':'4.36.0-rc2','mathlib':'048fffa1dbcd080d3058fab41d8c188168595c22','TauCeti':'b2350004c40546f72a9ed4f47921b94b9517174e','modules':records},indent=2)+'\n')
print('OK',len(records),'modules',flush=True)
