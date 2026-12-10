"""Independent exact tests of the phase09 encoding and multiplicity ideas.
These are finite tests, not Lean proofs. Requires Python 3 and NumPy.
"""
import numpy as np
from itertools import product

def rem(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def model(n):
    q=1<<n; p=q|9
    def xtime(a): return ((a<<1)^p) if a&(q>>1) else a<<1
    def mul(a,b):
        v=0
        while b:
            if b&1: v^=a
            a=xtime(a); b>>=1
        return v
    def ref(a,b):
        v=0
        for j in range(n):
            if b>>j&1: v^=a<<j
        return rem(v,p)
    def power(a,e):
        v=1
        while e:
            if e&1:v=mul(v,a)
            a=mul(a,a);e>>=1
        return v
    return q,p,xtime,mul,ref,power

for n in (5,7):
    q,p,xt,mul,ref,power=model(n)
    assert rem((1<<q)^2,p)==0
    a=1; seen=set()
    for _ in range(q-1):
        seen.add(a); a=xt(a)
    assert a==1 and seen==set(range(1,q))
    for x,y in product(range(q),repeat=2):
        assert mul(x,y)==ref(x,y)
        # functional on bit-polynomial encoding equals coordinate dot product
        v=sum(((x>>j)&1)*((y>>j)&1) for j in range(n))%2
        assert v==(x&y).bit_count()%2
    print(f'n={n}: modulus divisibility, power cycle ({len(seen)} elements), {q*q} multiplication/dot pairs PASS')

# Test all directions for two affine hyperplanes at n=9, i=1 (q=512).
n=9;q,p,xt,mul,ref,power=model(n)
# model p=521 may be reducible, choose an irreducible modulus independently.
p=0x203
assert all(rem(p,d) for k in range(1,n//2+1) for d in range(1<<k,1<<(k+1)))
def m(a,b):
    v=0
    while b:
        if b&1:v^=a
        b>>=1;a<<=1
        if a&q:a^=p
    return v
def pw(a,e):
    v=1
    while e:
        if e&1:v=m(v,a)
        a=m(a,a);e>>=1
    return v
def tr(a):
    s=a
    for _ in range(n-1):a=m(a,a);s^=a
    assert s in (0,1)
    return s
G=[pw(x,3) for x in range(q)]; assert len(set(G))==q
J=[0]*q
for x,g in enumerate(G):J[g]=x
B={0,1}; good=[]
for u in range(2,q):
    v=u^1; a=pw(u,q-4); b=pw(v,q-4)
    if a in B or b in B or a^b in B or G[u]==G[v]:continue
    good.append(u)
E=2+1*(2*2+4)+1
N=q-(8-2)*64
assert len(good)>=q-E and N>0
from collections import Counter
for eps in (0,1):
    C=Counter(); ordered=set(); counts=[]
    for u in good:
        v=u^1
        r=pw(u,1<<(n-1));s=r^1;delta=pw(r,4)^r
        inv=pw(delta,q-2); const=G[u]^G[v]
        assert delta
        local=0
        for t in range(q):
            zterm=pw(t,2)^const
            y=m(m(s,zterm)^m(pw(s,4),t),inv)
            z=m(m(r,zterm)^m(pw(r,4),t),inv)
            assert m(r,y)^m(s,z)==t
            X=(G[y],G[y^u],G[z],G[z^v])
            assert len(set(X))==4 and X[0]^X[1]^X[2]^X[3]==0
            if not all(tr(x)==eps for x in X):continue
            assert X not in ordered
            ordered.add(X);C[tuple(sorted(X))]+=1;local+=1
        counts.append(local)
        assert 8*local>=N
    assert max(C.values())<=24
    assert 24*8*len(C)>=(q-E)*N
    print(f'n=9 i=1 eps={eps}: good={len(good)}, local_min={min(counts)}, ordered={len(ordered)}, planes={len(C)}, max_multiplicity={max(C.values())}; lower bound PASS')
