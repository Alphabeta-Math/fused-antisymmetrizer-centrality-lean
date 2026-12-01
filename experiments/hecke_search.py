#!/usr/bin/env python3
"""Exact Hecke corner computation on faithful induced right module eH.
T_i^2=1+(q-q^-1)T_i; vectors indexed by minimal left-parabolic cosets.
For centrality use unnormalised Q=(sum_{p in P}q^ell(p)T_p); omitted
normalising factors are nonzero scalars at q=1,2. Gamma is CP eq. (40).
"""
from itertools import permutations
from collections import defaultdict
from fractions import Fraction
import argparse,json,time

def reduced(p):
 a=list(range(len(p))); w=[]
 for j,x in enumerate(p):
  i=a.index(x)
  while i>j:
   a[i-1],a[i]=a[i],a[i-1]; w.append(i-1); i-=1
 return tuple(w)

def words(k):
 def go(a,counts):
  if not any(counts): yield tuple(a); return
  for c,n in enumerate(counts):
   if n:
    counts[c]-=1;a.append(c);yield from go(a,counts);a.pop();counts[c]+=1
 return list(go([],list(k)))

class Corner:
 def __init__(self,k,q=2,mod=None):
  self.k=k;self.m=sum(k);self.r=len(k);self.mod=mod
  self.q=q%mod if mod else Fraction(q)
  self.qinv=pow(q,-1,mod) if mod else 1/self.q
  self.delta=self.q-self.qinv
  self.ws=words(k);self.idx={w:i for i,w in enumerate(self.ws)}
  self.base=tuple(c for c,n in enumerate(k) for _ in range(n));self.unit={self.idx[self.base]:1}
  self.trans=[]
  for i in range(self.m-1):
   tab=[]
   for w in self.ws:
    if w[i]==w[i+1]:tab.append((self.idx[w],0))
    else:
     t=list(w);t[i],t[i+1]=t[i+1],t[i];tab.append((self.idx[tuple(t)],1 if w[i]<w[i+1] else -1))
   self.trans.append(tab)
  self.gamma=[];s=0
  for a,n in enumerate(k[:-1],2):
   s+=n;self.gamma+=list(range(s-1,a-2,-1))
  self.Q=[];off=0
  for n in k:
   self.Q.append([(tuple(off+i for i in reduced(p)),len(reduced(p))) for p in permutations(range(n))]);off+=n
  self.Areps=[(reduced(p),(-self.qinv)**len(reduced(p))) for p in permutations(range(self.r))]
  self.reps=[];seen=set();off=[sum(k[:i]) for i in range(self.r+1)]
  for w in self.ws:
   orb=tuple(x for i in range(self.r) for x in sorted(w[off[i]:off[i+1]]))
   if orb not in seen:
    seen.add(orb);self.reps.append(orb)
 def clean(self,v):
  if self.mod:return {i:c%self.mod for i,c in v.items() if c%self.mod}
  return {i:c for i,c in v.items() if c}
 def add(self,terms):
  out=defaultdict(int)
  for v,c in terms:
   for i,a in v.items():out[i]+=a*c
  return self.clean(out)
 def gen(self,v,i,inverse=False):
  out=defaultdict(int);tab=self.trans[i]
  for j,c in v.items():
   t,flag=tab[j]
   if flag==0:out[j]+=self.q*c
   else:
    out[t]+=c
    if flag<0:out[j]+=self.delta*c
   if inverse:out[j]-=self.delta*c
  return self.clean(out)
 def word(self,v,w,inverse=False):
  for i in w:v=self.gen(v,i,inverse)
  return v
 def project(self,v):
  for block in self.Q:v=self.add((self.word(v,w),self.q**n) for w,n in block)
  return v
 def z(self,v):
  v=self.word(v,self.gamma)
  v=self.add((self.word(v,w),c) for w,c in self.Areps)
  v=self.word(v,reversed(self.gamma),True)
  return self.project(v)
 def repword(self,w):
  counts=[0]*self.r;offs=[sum(self.k[:i]) for i in range(self.r)];p=[]
  for c in w:p.append(offs[c]+counts[c]);counts[c]+=1
  return reduced(p)
 def y(self,v,w):return self.project(self.word(v,w))
 def check_relations(self):
  # Complete module verification of quadratic, braid and distant commuting relations.
  for j in range(len(self.ws)):
   v={j:1}
   for i in range(self.m-1):assert self.gen(self.gen(v,i),i)==self.add([(v,1),(self.gen(v,i),self.delta)])
   for i in range(self.m-2):assert self.word(v,[i,i+1,i])==self.word(v,[i+1,i,i+1])
   for i in range(self.m-1):
    for h in range(i+2,self.m-1):assert self.word(v,[i,h])==self.word(v,[h,i])
 def search(self,limit=None):
  z=self.z(self.unit)
  print('START',self.k,'q',self.q,'mod',self.mod,'dimension',len(self.ws),'double_cosets',len(self.reps),'gamma',[i+1 for i in self.gamma],flush=True)
  for j,rep in enumerate(self.reps[:limit]):
   w=self.repword(rep);a=self.y(z,w);b=self.z(self.y(self.unit,w));c=self.add([(a,1),(b,-1)])
   if c:
    first=min(c);print('COUNTEREXAMPLE',j,'word',[i+1 for i in w],'coset',self.ws[first],'coeff',str(c[first]),'support',len(c),flush=True)
    return {'k':self.k,'q':str(self.q),'mod':self.mod,'index':j,'gword':[i+1 for i in w],'witness_coset':self.ws[first],'coefficient':str(c[first]),'support':len(c)}
   print('PASS',j,flush=True)
  return {'k':self.k,'q':str(self.q),'mod':self.mod,'tested':len(self.reps[:limit]),'dimension':len(self.ws),'double_cosets':len(self.reps),'result':'all_zero'}

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--k',default='3,3,2');p.add_argument('--q',type=int,default=2);p.add_argument('--mod',type=int);p.add_argument('--limit',type=int);p.add_argument('--verify',action='store_true');p.add_argument('--output');args=p.parse_args()
 c=Corner(tuple(map(int,args.k.split(','))),args.q,args.mod)
 if args.verify:c.check_relations();print('RELATIONS VERIFIED',flush=True)
 out=c.search(args.limit)
 if args.output:open(args.output,'w').write(json.dumps(out,indent=2)+'\n')
