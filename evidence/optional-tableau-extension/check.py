import subprocess,sys
from pathlib import Path
p=Path('/tmp/fused-kernel-quantum/tableau-extension-check')
cmd=['lake','env','bash','/home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh','/run/user/1000/leanworkflow-db657b240849bf78.compile.lock','/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/lean','-j1','--root='+str(p),'-o',str(p/'PrefixReadingExtension.olean'),str(p/'PrefixReadingExtension.lean')]
r=subprocess.run(cmd,cwd='/home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean/formalization-kernel',text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(p/('attempt-'+sys.argv[1]+'.log')).write_text(r.stdout)
print(r.stdout);print('returncode',r.returncode);raise SystemExit(r.returncode)
