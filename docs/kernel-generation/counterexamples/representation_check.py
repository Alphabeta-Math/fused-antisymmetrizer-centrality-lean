#!/usr/bin/env python3
"""Exact rational seminormal tests of fused kernel-generation scalars.
No external Python dependencies. Convention T_i^2=1+(q-q^-1)T_i.
Checks PBW trace normalization, defining relations, relative norm and
original inverse-lift X in each irreducible, including noncommutative B.
"""
from fractions import Fraction as F
from itertools import permutations,combinations,product
from functools import lru_cache
import json,time

@lru_cache(None)
def partitions(n,cap=None):
 if n==0:return ((),)
 if cap is None:cap=n
 return tuple((i,)+p for i in range(min(n,cap),0,-1) for p in partitions(n-i,i))

@lru_cache(None)
def tableaux(lam):
 n=sum(lam)
 if not n:return ((),)
 out=[]
 for row,length in enumerate(lam):
  if row+1<len(lam) and lam[row+1]==length:continue
  small=list(lam);small[row]-=1
  if not small[row]:small.pop(row)
  out += [t+((row,length-1),) for t in tableaux(tuple(small))]
 return tuple(out)

def reduced(p):
 a=list(range(len(p)));out=[]
 for pos,x in enumerate(p):
  i=a.index(x)
  while i>pos:a[i-1],a[i]=a[i],a[i-1];out.append(i-1);i-=1
 return tuple(out)

def schur(lam,q):
 q=F(q);out=q**(-2*sum(i*l for i,l in enumerate(lam)))
 for i,length in enumerate(lam):
  for j in range(length):
   hook=length-j+sum(row>j for row in lam[i+1:])
   out*=sum(q**(2*t) for t in range(hook))
 return out

def vertical_removals(lam,r):
 out=[]
 for rows in combinations(range(len(lam)),r):
  nu=[n-(i in rows) for i,n in enumerate(lam)]
  if all(a>=b for a,b in zip(nu,nu[1:])):out.append(tuple(n for n in nu if n))
 assert len(out)==len(set(out))
 return out

def zero(d):return [[F(0) for _ in range(d)] for _ in range(d)]
def identity(d):return [[F(i==j) for j in range(d)] for i in range(d)]
def add(A,B):return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]
def scale(A,c):return [[a*c for a in x] for x in A]
def matmul(A,B):
 d=len(A);out=zero(d)
 for i in range(d):
  for k,a in enumerate(A[i]):
   if a:
    for j,b in enumerate(B[k]):
     if b:out[i][j]+=a*b
 return out

def tr(A):return sum(A[i][i] for i in range(len(A)))

class Irrep:
 def __init__(self,lam,q):
  self.lam=lam;self.q=F(q);self.delta=self.q-1/self.q
  ts=tableaux(lam);self.d=len(ts);idx={t:i for i,t in enumerate(ts)};self.gens=[]
  for j in range(sum(lam)-1):
   cols=[]
   for t in ts:
    diff=(t[j+1][1]-t[j+1][0])-(t[j][1]-t[j][0])
    a=self.q*F(1,diff) if self.q**2==1 else self.delta/(1-self.q**(-2*diff))
    swapped=list(t);swapped[j],swapped[j+1]=swapped[j+1],swapped[j];swapped=tuple(swapped)
    terms=[(idx[t],a)]
    if swapped in idx:terms.append((idx[swapped],1/self.q+a))
    cols.append(terms)
   self.gens.append(cols)
 def leftgen(self,M,j,inverse=False):
  out=zero(self.d)
  for col,terms in enumerate(self.gens[j]):
   for row,coef in terms:
    for h,a in enumerate(M[col]):
     if a:out[row][h]+=coef*a
  return add(out,scale(M,-self.delta)) if inverse else out
 def leftword(self,M,w,inverse=False):
  for j in reversed(w):M=self.leftgen(M,j,inverse)
  return M
 def word(self,w,inverse=False):return self.leftword(identity(self.d),w,inverse)
 def verify_relations(self):
  I=identity(self.d)
  for j in range(len(self.gens)):
   assert self.word([j,j])==add(I,scale(self.word([j]),self.delta))
  for j in range(len(self.gens)-1):assert self.word([j,j+1,j])==self.word([j+1,j,j+1])
  for j in range(len(self.gens)):
   for k in range(j+2,len(self.gens)):assert self.word([j,k])==self.word([k,j])
 def anti(self,r):
  A=zero(self.d)
  for p in permutations(range(r)):
   w=reduced(p);A=add(A,scale(self.word(w),(-1/self.q)**len(w)))
  return A
 def norm(self,r):
  A=self.anti(r);Z=zero(self.d);m=sum(self.lam)
  for subset in combinations(range(m),r):
   d=tuple(subset)+tuple(x for x in range(m) if x not in subset);w=reduced(d)
   Z=add(Z,matmul(self.leftword(A,w),self.word(tuple(reversed(w)))))
  return Z
 def symmetrizer(self,k):
  E=identity(self.d);off=0
  for n in k:
   P=zero(self.d);D=F(0)
   for p in permutations(range(n)):
    w=reduced(p);P=add(P,scale(self.word(tuple(j+off for j in w)),self.q**len(w)));D+=self.q**(2*len(w))
   E=matmul(E,scale(P,1/D));off+=n
  return E
 def fused(self,k):
  gamma=[];s=0
  for i,n in enumerate(k[:-1],2):s+=n;gamma+=list(range(s-1,i-2,-1))
  E=self.symmetrizer(k);A=self.anti(len(k));G=self.word(gamma)
  Ginv=self.word(tuple(reversed(gamma)),inverse=True)
  assert matmul(G,Ginv)==identity(self.d)
  return matmul(matmul(matmul(matmul(E,G),A),Ginv),E),E


def run(m,r,k,q):
 result={'m':m,'r':r,'k':k,'q':q,'partitions':[]}
 reps={lam:Irrep(lam,q) for lam in partitions(m)}
 assert sum(V.d**2 for V in reps.values())==__import__('math').factorial(m)
 for V in reps.values():V.verify_relations()
 for p in permutations(range(m)):
  w=reduced(p)
  trace=sum(tr(V.word(w))/schur(lam,q) for lam,V in reps.items())
  assert trace==int(not w),('canonical trace',m,q,p,trace)
 result['canonical_trace_checked_on_all_PBW_basis_elements']=__import__('math').factorial(m)
 beta=__import__('functools').reduce(lambda a,n:a*sum(F(q)**(2*j) for j in range(n)),k,F(1))
 sign_s=schur((1,)*r,q)
 for lam,V in reps.items():
  A=V.anti(r);assert matmul(A,A)==scale(A,sign_s)
  nus=vertical_removals(lam,r)
  predicted=schur(lam,q)*sum((1/schur(nu,q) for nu in nus),F(0))
  Z=V.norm(r);assert Z==scale(identity(V.d),predicted),('norm',q,lam)
  X,E=V.fused(k)
  assert matmul(E,E)==E
  assert matmul(matmul(E,Z),E)==scale(X,beta),('compression',q,lam)
  if len(lam)<r:
   assert X==zero(V.d)
  elif len(lam)==r:
   nu=tuple(n-1 for n in lam if n>1)
   assert nus==[nu]
   scalar=schur(lam,q)/(beta*schur(nu,q));assert scalar
   assert X==scale(E,scalar),('X scalar',q,lam)
  else:
   assert E==zero(V.d),('corner row support',q,lam)
  result['partitions'].append({'lambda':lam,'dim':V.d,'schur':str(schur(lam,q)),
   'vertical_removals':nus,'norm_scalar':str(predicted),'corner_rank':str(tr(E)),
   'X_scalar_on_nonzero_corner':str(predicted/beta) if tr(E) else None})
 result['all_checks_passed']=True
 return result

if __name__=='__main__':
 results=[]
 for k,r in [((2,2,1),3),((2,2,2),3),((3,2),2)]:
  for q in (1,2,-1):
   out=run(sum(k),r,k,q);results.append(out);print('PASS',k,'r',r,'q',q,'PBW',out['canonical_trace_checked_on_all_PBW_basis_elements'],flush=True)
 open('/tmp/fused-kernel-counterexamples/results.json','w').write(json.dumps(results,indent=2)+'\n')
