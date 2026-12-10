from gold_inverse import Field,param
from random import Random

def trial(K,i,k,seed):
    rng=Random(seed);q=K.q;d=(1<<i)+1
    basis=[];B=[0]
    while len(basis)<k:
        b=rng.randrange(1,q)
        if b not in B:
            basis.append(b);B += [b^x for x in B]
    ratios={K.div(b,a) for a in B[1:] for b in B[1:]}
    for u in range(2,q):
        v=u^1;eta=K.p(u,-d);etav=K.p(v,-d)
        if any(t in B for t in (eta,etav,eta^etav)):continue
        if K.p(K.div(v,u),d) in ratios:continue
        break
    else:raise AssertionError('no good u')
    hist=[0]*(1<<(3*k))
    masks=[sum(K.trace(b,x)<<j for j,b in enumerate(basis)) for x in K.xs]
    for x,y,z,w in param(K,i,u):
        hist[(masks[x]<<(2*k)) | (masks[z]<<k) | masks[x^y]]+=1
    for a in range(1,len(hist)):
        W=sum(h*(-1 if (a&b).bit_count()%2 else 1) for b,h in enumerate(hist))
        if a<1<<k:assert W==0
        else:assert W*W<=8*q
    m=min(hist[(e<<(2*k))|(e<<k)] for e in range(1<<k))
    if K.n>=6*k+3:assert m>0
    print('n,i,k,seed',K.n,i,k,seed,'u',u,'min target count',m,'PASS',flush=True)
    return len(hist)-1

if __name__=='__main__':
    cases=freq=0
    for n,k,ii in [(9,2,[1,2,4]),(11,2,[1,3,5]),(15,2,[1,2,4,7]),(11,3,[1,3,5]),(15,3,[1,4,7])]:
        K=Field(n)
        for i in ii:
            for j in range(2):
                freq+=trial(K,i,k,n*1000+i*10+j);cases+=1
    print('TOTAL',cases,'samples',freq,'nontrivial character checks ALL PASS')
