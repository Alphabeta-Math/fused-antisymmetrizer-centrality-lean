#!/usr/bin/env python3
"""Compile only the selected byte-identical owner diagram source closure."""
from pathlib import Path
import subprocess,json,hashlib
p=Path(__file__).resolve().parents[1]
manifest=json.loads((p/'provenance/owner-mackey-core.json').read_text())
logs=p/'evidence/owner-mackey-core';logs.mkdir(exist_ok=True)
dirty=False
for record in manifest['modules']:
 n=record['module']; rel=n.replace('.','/')
 src=p/'vendor/mackey-core'/(rel+'.lean');out=p/'.lake/build/lib/lean'/(rel+'.olean')
 assert hashlib.sha256(src.read_bytes()).hexdigest()==record['sourceSha256'],n
 if dirty or not out.exists():
  dirty=True;out.parent.mkdir(parents=True,exist_ok=True)
  print('compile',n,flush=True)
  r=subprocess.run(['lake','env','lean','--root='+str(p/'vendor/mackey-core'),'-o',str(out),'-i',str(out.with_suffix('.ilean')),str(src)],cwd=p,capture_output=True,text=True)
  (logs/(n+'.log')).write_text(r.stdout+r.stderr)
  if r.returncode:raise SystemExit('FAILED '+n)
 record['oleanSha256']=hashlib.sha256(out.read_bytes()).hexdigest()
(logs/'compiled-closure.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('OK',len(manifest['modules']),'owner modules',flush=True)
