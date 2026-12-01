from functools import lru_cache
from itertools import combinations_with_replacement
from fractions import Fraction
from math import factorial
import json

@lru_cache(None)
def partitions(n,b=None):
 if n==0:return ((),)
 if b is None:b=n
 return tuple((a,)+t for a in range(min(n,b),0,-1) for t in partitions(n-a,a))
def prefix(p,a):return sum(p[:a])
def dominates(p,k):return all(prefix(p,a)>=prefix(k,a) for a in range(1,max(len(p),len(k))+1))
def hstrip(lam,mu):return all((lam[i] if i<len(lam) else 0)>=(mu[i] if i<len(mu) else 0)>=(lam[i+1] if i+1<len(lam) else 0) for i in range(max(len(lam),len(mu))))
def greedy(lam,c):
 i=sum(a>=c for a in lam)
 mu=lam[:i-1]+(lam[i-1]-c+(lam[i] if i<len(lam) else 0),)+lam[i+1:]
 return tuple(a for a in mu if a)
def repaired(lam,k,r):
 mu=greedy(lam,k[-1])
 if len(mu)>=r:return mu
 delta=[0]+[prefix(lam,a)-prefix(k,a) for a in range(1,r+1)]
 j=max(a for a in range(r) if delta[a]==0)+1
 jp=j
 while jp<r and lam[jp]==lam[j-1]:jp+=1
 assert jp<r
 v=list(mu)+[0]*(r-len(mu));v[jp-1]-=1;v[r-1]+=1
 return tuple(a for a in v if a)
def schur_group(lam):
 hooks=1
 for i,row in enumerate(lam):
  for j in range(row):hooks*=row-j+sum(v>j for v in lam[i+1:])
 return hooks

checks=0;fail=[];false_claim=0
for n in range(4,6):
 for asc in combinations_with_replacement(range(1,5),n):
  k=tuple(reversed(asc))
  if sum(k)>18:continue
  for lam in partitions(sum(k)):
   if not dominates(lam,k):continue
   for r in range(3,n):
    if len(lam)<r:continue
    checks+=1
    mu=repaired(lam,k,r) if len(lam)==r else greedy(lam,k[-1])
    if not (len(mu)>=r and hstrip(lam,mu) and dominates(mu,k[:-1]) and sum(mu)==sum(k[:-1])):
     fail.append((k,r,lam,mu))
    if len(lam)==r:
     d=[0]+[prefix(lam,a)-prefix(k,a) for a in range(1,r+1)]
     j=max(a for a in range(r) if d[a]==0)+1;jp=j
     while jp<r and lam[jp]==lam[j-1]:jp+=1
     if greedy(lam,k[-1])[:jp]!=lam[:jp]:false_claim+=1

# Source's ordering counterexample; only length-three predecessor at level3 is111.
k=(1,1,1,3);lam=(3,2,1);mu=(1,1,1)
assert dominates(lam,tuple(sorted(k,reverse=True))) and not hstrip(lam,mu)
# Exact q=1 corner eigenvalues for the first noncommutative r=3 example.
ks=(2,2,2);eig=[]
for lam in partitions(sum(ks)):
 if dominates(lam,ks) and len(lam)==3:
  nu=tuple(a-1 for a in lam if a>1)
  eig.append({'lambda':lam,'nu':nu,'norm_eigen':str(Fraction(schur_group(lam),schur_group(nu))),'X_eigen':str(Fraction(schur_group(lam),8*schur_group(nu)))})
r={'sorted_propagation_cases_checked':checks,'repaired_propagation_failures':fail,'cases_refuting_source_first_jprime_rows_unchanged':false_claim,'unsorted_counterexample':{'k':k,'N':2,'lambda':lam,'base_bad_shape':mu},'classical_eigenvalue_checks':eig}
# Correct overwritten loop variable in displayed source counterexample.
r['unsorted_counterexample']['lambda']=(3,2,1)
open('/tmp/fused-kernel-classical/counterexample-search.json','w').write(json.dumps(r,indent=2)+'\n')
print(json.dumps(r,indent=2))
