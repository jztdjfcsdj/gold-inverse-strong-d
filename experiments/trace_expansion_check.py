"""Independent exact checks of phase06 identities; not a Lean proof."""
from random import Random
rng=Random(606)

def check(n,p):
    q=1<<n
    def mul(a,b):
        z=0
        while b:
            if b&1: z ^= a
            b >>= 1
            a <<= 1
            if a&q: a ^= p
        return z
    def frob(x,i):
        for _ in range(i%n): x=mul(x,x)
        return x
    def tr(x):
        z=0
        for _ in range(n): z^=x; x=mul(x,x)
        assert z in (0,1)
        return z
    def prod(*args):
        z=1
        for x in args: z=mul(z,x)
        return z
    total=0
    for i in range(1,n):
        for _ in range(64):
            a,A,B,C=[rng.randrange(q) for _ in range(4)]
            sig=lambda x:frob(x,i)
            P=prod(a,B,sig(A))
            Q=frob(prod(a,A,sig(A)),-i)^prod(a,B,sig(B))
            def rem(t):
                return tr(prod(a,prod(A,sig(B),sig(t),sig(t))^prod(A,sig(C),sig(t))^prod(B,sig(C),t)^prod(C,sig(A),sig(sig(t)))^prod(C,sig(B),sig(t))))
            for t in range(q):
                y=prod(A,sig(t))^prod(B,t)^C
                assert tr(prod(a,y,sig(y))) == (tr(prod(P,t,sig(sig(t)))^prod(Q,t,sig(t)))^rem(t)^tr(prod(a,C,sig(C))))
                u=rng.randrange(q)
                assert rem(t^u)==rem(t)^rem(u)
                total+=1
    print(f'n={n}, exact expansion/additivity checks={total}')
check(5,0x29)
check(7,0x89)
for k in range(1,16):
    for l in range(3*k,3*k+12):
        q=2**(2*l+3); w=2**(l+3)
        assert w*w==8*q and q-(2**(3*k)-2**k)*w>0
print('180 integer threshold checks passed; finite checks only')
