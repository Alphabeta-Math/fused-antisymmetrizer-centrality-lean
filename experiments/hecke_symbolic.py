#!/usr/bin/env python3
"""Reuse induced-module computation over Z[q,q^-1], with exact sparse Laurent polynomials."""
from hecke_search import Corner,reduced,permutations
from pathlib import Path
import json,sys
class LP:
 __slots__=('v',)
 def __init__(self,v=0):
  if isinstance(v,LP):self.v=v.v
  elif isinstance(v,dict):self.v=tuple(sorted((i,c) for i,c in v.items() if c))
  else:self.v=((0,v),) if v else ()
 def __bool__(self):return bool(self.v)
 def __eq__(self,b):return self.v==LP(b).v
 def __add__(self,b):
  b=LP(b);v=dict(self.v)
  for i,c in b.v:v[i]=v.get(i,0)+c
  return LP(v)
 __radd__=__add__
 def __neg__(self):return LP({i:-c for i,c in self.v})
 def __sub__(self,b):return self+-LP(b)
 def __rsub__(self,b):return LP(b)+-self
 def __mul__(self,b):
  b=LP(b);v={}
  for i,c in self.v:
   for j,d in b.v:v[i+j]=v.get(i+j,0)+c*d
  return LP(v)
 __rmul__=__mul__
 def __pow__(self,n):
  assert len(self.v)==1
  i,c=self.v[0]
  assert n>=0 or abs(c)==1
  return LP({i*n:c**n})
 def __str__(self):return repr(self.v)
 def eval(self,q):return sum(c*q**i for i,c in self.v)

class SymbolicCorner(Corner):
 def __init__(self,k):
  super().__init__(k,2)
  self.q=LP({1:1});self.qinv=LP({-1:1});self.delta=self.q-self.qinv
  self.Areps=[(reduced(p),(-self.qinv)**len(reduced(p))) for p in permutations(range(self.r))]

if __name__=='__main__':
 k=tuple(map(int,sys.argv[1].split(',')));c=SymbolicCorner(k)
 c.check_relations();print('SYMBOLIC RELATIONS VERIFIED',flush=True)
 out=c.search();out['ring']='Z[q,q^-1]';out['verified_relations']='quadratic, braid, distant commutation on every basis vector'
 output=Path(sys.argv[2]) if len(sys.argv)>2 else Path('symbolic-'+''.join(map(str,k))+'.json')
 output.write_text(json.dumps(out,indent=2)+'\n')
