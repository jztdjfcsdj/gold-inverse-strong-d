"""Exact certificates for strong D-property of compositional inverses of Gold permutations.
No dependencies except Python stdlib; independently checks n=5,7 by all planes with output sum 1.
Then checks the general proof's parametric construction and rank estimate on finite samples.
"""
from math import gcd,isqrt
from random import Random
from collections import Counter
# Full nonzero power cycle verified in Field.__init__.
POLY={5:0b100101,7:0b10000011,9:0b1000010001,11:0b100000000101,15:(1<<15)|3}
def mul(x,y,n):
    z=0
    while y:
        if y&1:z^=x
        y>>=1;x<<=1
        if x>>n:x^=POLY[n]
    return z

class Field:
    def __init__(self,n):
        self.n=n;self.q=1<<n;self.xs=range(self.q)
        # log tables using a generator, verify exact distinct powers
        for g in range(2,self.q):
            exp=[1]
            for _ in range(self.q-2):exp.append(mul(exp[-1],g,n))
            if len(set(exp))==self.q-1 and mul(exp[-1],g,n)==1:break
        else:raise AssertionError('no generator')
        self.exp=exp;self.log={x:i for i,x in enumerate(exp)}
        self.tr=[0]*self.q
        for x in self.xs:
            y=x;z=x
            for _ in range(n-1):y=self.m(y,y);z^=y
            assert z in (0,1);self.tr[x]=z
    def m(self,x,y):
        return 0 if not x or not y else self.exp[(self.log[x]+self.log[y])%(self.q-1)]
    def p(self,x,k):
        if not x:return int(k==0)
        return self.exp[(self.log[x]*k)%(self.q-1)]
    def div(self,x,y):
        assert y
        return self.m(x,self.p(y,-1))
    def trace(self,a,x):return self.tr[self.m(a,x)]

def direct_small(n,i):
    K=Field(n);q=K.q;d=(1<<i)+1
    G=[K.p(x,d) for x in K.xs];assert len(set(G))==q
    # In output coordinates y, the required sum is 1. Enumerate all unordered 4-sets.
    planes=[]
    for y1 in range(q):
        for y2 in range(y1+1,q):
            for y3 in range(y2+1,q):
                y4=1^y1^y2^y3
                if y4<=y3:continue
                x1,x2,x3,x4=map(G.__getitem__,(y1,y2,y3,y4))
                if x1^x2^x3^x4:continue
                planes.append((x1,x2,x3,x4))
    counts=[]
    for a in range(1,q):
        ct=[0,0]
        for P in planes:
            eps=K.trace(a,P[0])
            if all(K.trace(a,x)==eps for x in P[1:]):ct[eps]+=1
        assert min(ct)>0,(n,i,a,ct)
        counts.extend(ct)
    print('direct exhaustive',n,i,'planes for c=1',len(planes),'(a,eps)',len(counts),'min',min(counts),'max',max(counts),'PASS',flush=True)
    return len(counts)

def param(K,i,u):
    q=K.q;s=1<<i;v=u^1
    r=K.p(u,1<<(K.n-i));r1=r^1
    assert K.p(r,s)==u and K.p(r1,s)==v
    D=K.p(r,s*s-1)^K.p(r1,s*s-1);assert D
    C=K.p(u,s+1)^K.p(v,s+1)
    ay=K.p(K.m(r,D),-1);az=K.p(K.m(r1,D),-1)
    by=K.p(r1,s*s-1);bz=K.p(r,s*s-1)
    out=[]
    for t in K.xs:
        y=K.m(ay,K.p(t,s)^K.m(by,t)^C)
        z=K.m(az,K.p(t,s)^K.m(bz,t)^C)
        assert K.m(r,y)^K.m(r1,z)==t
        ys=(y,y^u,z,z^v);assert len(set(ys))==4
        xs=tuple(K.p(a,s+1) for a in ys)
        assert xs[0]^xs[1]^xs[2]^xs[3]==0
        out.append(xs)
    assert len(set((xs[0],xs[2]) for xs in out))==q
    return out

def proof_checks(n,i):
    K=Field(n);q=K.q;s=1<<i;d=s+1
    rng=Random(20261207+n*100+i)
    params={}
    As=list(range(1,q)) if n<=7 else rng.sample(range(1,q),50)
    # Exact count for each chosen A, using first good u. All A in n<=7.
    worst=10**9;wsmax=0;smallfails=0
    for A in As:
        for u in range(2,q):
            v=u^1
            a=K.p(u,-d);b=K.p(v,-d)
            if A not in (a,b,a^b):break
        else:raise AssertionError('no good u')
        if u not in params:params[u]=param(K,i,u)
        rows=params[u]
        hist=[0]*8
        for x,y,z,w in rows:
            bits=(K.trace(A,x)<<2)|(K.trace(A,z)<<1)|K.trace(A,x^y)
            hist[bits]+=1
        for mask in range(1,8):
            W=sum(v*(-1 if (k&mask).bit_count()%2 else 1) for k,v in enumerate(hist))
            if mask==1:assert W==0
            else:
                assert W*W<=8*q,(n,i,A,u,mask,W)
                wsmax=max(wsmax,abs(W))
        m=min(hist[0],hist[6]);worst=min(worst,m)
        if n>=9:assert m>0
        elif m==0:smallfails+=1
        for eps in (0,1):
            # In each successful category explicitly verify a witness.
            if hist[6*eps]:
                assert any(all(K.trace(A,x)==eps for x in P) for P in rows)
    print('param checks',n,i,'A count',len(As),'u count',len(params),'min solutions',worst,'max |W|',wsmax,'small first-u failures',smallfails,flush=True)
    return len(As)

if __name__=='__main__':
    a=b=0
    for n in (5,7):
        for i in range(1,n):
            if gcd(i,n)==1:a+=direct_small(n,i)
    for n in (5,7,9,11):
        for i in range(1,n):
            if gcd(i,n)==1:b+=proof_checks(n,i)
    print('TOTAL direct (A,eps)',a,'param A tests',b,'ALL PASS')
