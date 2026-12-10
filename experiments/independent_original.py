"""Independent stage-2 audit checks, 2026-12-07.
Requires Python 3.10+ and NumPy. No imports from the submitted research archive.
The n=5,7 checks are exhaustive; the high-codimension checks are samples.
The polynomial irreducibility test checks all monic divisors up to half degree.
"""
# independent field construction via polynomial division and exhaustive affine flats in INPUT coordinates.
import numpy as np, math, itertools, hashlib
def rem(a,b):
 while a and a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
 return a
def choose_poly(n,exclude=()):
 for p in range((1<<n)+1,1<<(n+1),2):
  if p in exclude: continue
  if all(rem(p,d) for k in range(1,n//2+1) for d in range(1<<k,1<<(k+1))):
   return p
def mkfield(n,exclude=()):
 p=choose_poly(n,exclude); q=1<<n
 def mul(a,b):
  c=0
  for j in range(n):
   if b>>j&1:c^=a<<j
  return rem(c,p)
 def pw(a,e):
  v=1
  while e:
   if e&1:v=mul(v,a)
   a=mul(a,a); e>>=1
  return v
 return p,mul,pw
def flatarray(n):
 q=1<<n; planes=[]
 # each direction D: sorted nonzero elements u<v<w=u^v; choose coset min x
 for u in range(1,q):
  for v in range(u+1,q):
   w=u^v
   if w<=v:continue
   for x in range(q):
    if x<min(x^u,x^v,x^w):planes.append((x,x^u,x^v,x^w))
 assert len(planes)==q*(q-1)*(q-2)//24
 return np.array(planes)
for n,exclude in [(5,[37]),(7,[131])]:
 p,mul,pw=mkfield(n,exclude); q=1<<n; flats=flatarray(n)
 # coordinate dot hyperplanes (not trace). all nonzero binary linear functionals.
 print('n',n,'poly',hex(p),'all input flats',len(flats))
 for i in range(1,n):
  if math.gcd(i,n)!=1:continue
  d=(1<<i)+1; J=np.array([pw(x,pow(d,-1,q-1)) for x in range(q)])
  assert len(set(J))==q and all(pw(int(J[x]),d)==x for x in range(q))
  color=np.bitwise_xor.reduce(J[flats],axis=1)
  assert np.all(color!=0)
  P=flats[color==1]; counts=[]
  for a in range(1,q):
   mask=np.array([(a&x).bit_count()%2 for x in range(q)])
   M=mask[P].sum(axis=1); counts.extend([int(sum(M==0)),int(sum(M==4))])
  print(i,len(P),len(counts),min(counts),max(counts))

# independent high-codim check: choose good u, enumerate solutions by matching derivative fibers,
# not by t-parameter; test all Fourier coefficients by direct histogram WHT.
from random import Random
def high(n,i,k,seed,exclude=()):
 p,mul,pw=mkfield(n,exclude);q=1<<n
 # primitive generator verified, used for efficient multiplication
 for gen in range(2,q):
  E=[1]
  for j in range(q-2): E.append(mul(E[-1],gen))
  if len(set(E))==q-1 and mul(E[-1],gen)==1:break
 else: raise ValueError()
 log={x:j for j,x in enumerate(E)}
 def m(x,y): return E[(log[x]+log[y])%(q-1)] if x and y else 0
 def power(x,a):return E[(log[x]*a)%(q-1)] if x else 0
 tr=[]
 for x in range(q):
  y=x; h=x
  for j in range(n-1):
   y=m(y,y);h^=y
  assert h in (0,1)
  tr.append(h)
 rng=Random(seed);B={0};basis=[]
 while len(basis)<k:
  v=rng.randrange(1,q)
  if v not in B: basis.append(v); B|={v^b for b in B}
 d=(1<<i)+1
 badrat={m(b,power(a,-1)) for a in B-{0} for b in B-{0}}
 good=[]
 for u in range(2,q):
  v=u^1; a=power(u,-d); b=power(v,-d)
  if a in B or b in B or a^b in B or power(m(v,power(u,-1)),d) in badrat:continue
  good.append(u)
 # sample first good
 u=good[0];v=u^1
 G=[power(x,d) for x in range(q)]
 fibers={}
 for z0 in range(q):
  w=G[z0]^G[z0^v]
  fibers.setdefault(w,[]).append(z0)
 assert all(len(f)==2 for f in fibers.values())
 mask=[sum(tr[m(b,x)]<<j for j,b in enumerate(basis)) for x in range(q)]
 hist=[0]*(1<<(3*k)); num=0
 for y in range(q):
  w=G[y]^G[y^u]
  for z0 in fibers.get(w,()):
   assert len({y,y^u,z0,z0^v})==4
   hist[(mask[G[y]]<<(2*k))|(mask[G[z0]]<<k)|mask[w]]+=1
   num+=1
 assert num==q
 ws=[sum((-1 if (a&b).bit_count()%2 else 1)*h for b,h in enumerate(hist)) for a in range(len(hist))]
 assert not any(ws[1:1<<k]) and max(w*w for w in ws[1<<k:])<=8*q
 count=[hist[(eps<<(2*k))|(eps<<k)] for eps in range(1<<k)]
 print(n,i,k,hex(p),'good',len(good),'u',u,'solutions',num,'maxW',max(map(abs,ws[1:])), 'target counts',count)
 if n>=6*k+3: assert min(count)>0
for args in [(9,1,1,17,[529]),(9,4,1,29,[529]),(11,5,2,19,[2053]),(15,7,2,23,[32771]),(15,4,3,31,[32771])]:
 high(*args)

# Independent small-dimension checks for other selected results.
from collections import Counter
from functools import reduce
from operator import xor
P3=[tuple(map(int,P)) for P in flatarray(3)]
D=set(range(2,8))
Pdel=[P for P in P3 if set(P)<=D]
hcnt=Counter()
for f in itertools.product(range(4),repeat=6):
 H=dict(zip(sorted(D),f))
 hcnt[sum(reduce(xor,[H[x] for x in P])==0 for P in Pdel)]+=1
print('R10 n=3 two holes',hcnt)
P4=[tuple(map(int,P)) for P in flatarray(4)]
for f in [(0,0,0,0,14,9,15,0,8,6,4,12,3,2,1),(0,0,0,0,9,10,8,0,7,5,4,11,3,2,1)]:
 H=dict(enumerate(f,1))
 assert all(reduce(xor,[H[x] for x in P])!=0 for P in P4 if 0 not in P)
 bad={reduce(xor,[H[x] for x in P if x]) for P in P4 if 0 in P}
 print('R06 allowable',sorted(set(range(16))-bad))
H=(0,7,2,7,3,0,3,1,5,2,0,6,0,0,7,6)
Z=[P for P in P4 if reduce(xor,[H[x] for x in P])==0]
du=max(max(Counter(H[x]^H[x^u] for x in range(16)).values()) for u in range(1,16))
print('R04 counterexample',du,Z,'isolated',sorted(set(range(16))-set().union(*map(set,Z))),'xor incidence',reduce(xor,[sum(1<<x for x in P) for P in Z]))
# check all nonzero projected R05 etc sample n=3 for minimal collisions
cap=Counter()
for values in itertools.product(range(4),repeat=7):
 f=(0,)+values
 if any(max(Counter(f[x]^f[x^u] for x in range(8)).values())>4 for u in range(1,8)):continue
 zeros=[P for P in P3 if reduce(xor,[f[x] for x in P])==0]
 cap[(len(zeros),len(set().union(*map(set,zeros))),reduce(xor,f))]+=1
print('R04 n3 capacity',cap)
