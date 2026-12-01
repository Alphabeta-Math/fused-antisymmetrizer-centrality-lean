#!/usr/bin/env python3
from itertools import combinations
from hecke_symbolic import SymbolicCorner, LP
from hecke_search import Corner,reduced
import json,sys

def norm(c,v):
 out={};ncosets=0
 for subset in combinations(range(c.m),c.r):
  d=tuple(subset)+tuple(i for i in range(c.m) if i not in subset);w=reduced(d)
  v1=c.word(v,w);v1=c.add((c.word(v1,a),coef) for a,coef in c.Areps);v1=c.word(v1,reversed(w));out=c.add([(out,1),(v1,1)]);ncosets+=1
 return out,ncosets

def scalar(c):
 out=1
 for k in c.k:out*=sum(c.q**(2*i) for i in range(k))
 return out

if __name__=='__main__':
 k=tuple(map(int,sys.argv[1].split(',')));c=SymbolicCorner(k) if len(sys.argv)<3 else Corner(k,int(sys.argv[2]))
 v,n=norm(c,c.unit);v=c.project(v);z=c.z(c.unit);diff=c.add([(v,1),(z,-scalar(c))]);print('norm sandwich identity',not diff,'cosets',n,'support',len(v),'scalar',str(scalar(c)),flush=True)
 if diff:
  i=min(diff);print('failed coset',c.ws[i],'coefficient',str(diff[i]))
 # Check central norm on full module using cyclic base: norm acts from right.
 for i in range(c.m-1):
  a,_=norm(c,c.gen(c.unit,i));b=c.gen(norm(c,c.unit)[0],i)
  assert a==b,('norm centrality failed',i)
 print('norm centrality on cyclic generator verified')
