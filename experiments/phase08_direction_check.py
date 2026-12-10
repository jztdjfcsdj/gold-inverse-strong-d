"""Independent check of the new common denominator and degree-two adjoint.
Finite check only: n=5,7, all coprime i, all permitted r, all t, all h roots.
No Lean execution. Uses explicit polynomial arithmetic with two fixed moduli.
"""
from math import gcd
from functools import reduce
from operator import xor

def run(n,p):
    q=1<<n
    def mul(a,b):
        c=0
        while b:
            if b&1:c^=a
            a<<=1
            if a&q:a^=p
            b>>=1
        return c
    M=[[mul(a,b) for b in range(q)] for a in range(q)]
    def m(*args):return reduce(lambda a,b:M[a][b],args,1)
    def pw(x,e):
        y=1
        while e:
            if e&1:y=m(x,y)
            x=m(x,x);e>>=1
        return y
    inv=[0]+[pw(x,q-2) for x in range(1,q)]
    assert all(m(x,inv[x])==1 for x in range(1,q))
    tr=[reduce(xor,(pw(x,1<<j) for j in range(n)),0) for x in range(q)]
    assert set(tr)=={0,1}
    cnt=[0]*4
    for i in range(1,n):
        if gcd(i,n)!=1:continue
        sig=[pw(x,1<<i) for x in range(q)]
        ss=[sig[sig[x]] for x in range(q)]
        G=[m(x,sig[x]) for x in range(q)]
        for r in range(2,q):
            s=r^1;u=sig[r];v=sig[s];delta=ss[r]^r
            assert delta
            E=G[u]^G[v]; A=m(s,inv[delta]);D=m(ss[s],inv[delta]);C=m(A,E)
            Ap=m(r,inv[delta]);Dp=m(ss[r],inv[delta]);Cp=m(Ap,E)
            denom=m(delta,sig[delta])
            assert m(D,sig[A],denom)==G[v] and m(Dp,sig[Ap],denom)==G[u]
            cnt[0]+=1
            c2=m(u,sig[A]);c1=m(u,sig[D])^m(sig[u],A);c0=m(sig[u],D)
            assert c0
            adj=[m(c2,h)^m(sig[c1],sig[h])^m(ss[c0],ss[h]) for h in range(q)]
            aa=inv[G[u]];bb=inv[G[v]]
            assert {h for h,x in enumerate(adj) if x==0}=={0,aa,bb,aa^bb}
            cnt[1]+=q
            base=G[C^u]^G[C]
            for t in range(q):
                y=m(A,sig[t])^m(D,t)^C;z=m(Ap,sig[t])^m(Dp,t)^Cp
                w=G[y^u]^G[y]
                assert m(r,y)^m(s,z)==t
                assert m(ss[r],y)^m(ss[s],z)==sig[t]^E
                assert w==G[z^v]^G[z]
                dlin=m(c2,ss[t])^m(c1,sig[t])^m(c0,t)
                assert dlin==w^base
                assert tr[m(aa,w)]==tr[m(bb,w)]==1
                cnt[2]+=1
                # Deterministic sampled h for each t, plus full root membership above.
                h=(r*17+t*31+i)%q
                assert tr[m(h,dlin)]==tr[m(adj[h],ss[t])]
                cnt[3]+=1
    print(f'n={n}: coefficients={cnt[0]}, adjoint roots tested={cnt[1]}, parameter pairs={cnt[2]}, adjoint trace samples={cnt[3]}')
    return cnt
if __name__=='__main__':
    a=run(5,0x29);b=run(7,0x89)
    print('total:',[x+y for x,y in zip(a,b)])
