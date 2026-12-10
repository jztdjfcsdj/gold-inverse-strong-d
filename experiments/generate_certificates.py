"""Generate witness tables; independent exact checker for the Lean arithmetic model.
Run from the repository root. Python is NOT a trusted part of the Lean proof.
"""
from itertools import combinations
from pathlib import Path
from math import gcd

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'GoldStrongD' / 'Certificates'

def rem(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def poly_mul(a,b,p):
    v=0
    while b:
        if b&1: v ^= a
        a <<= 1; b >>= 1
    return rem(v,p)

def pow_poly(a,e,p):
    v=1
    while e:
        if e&1: v=poly_mul(v,a,p)
        a=poly_mul(a,a,p); e//=2
    return v

def xorN(n,a,b):
    if n==0: return 0
    return (a%2+b%2)%2+2*xorN(n-1,a//2,b//2)

def model_mul(n,p,a,b):
    q=2**n
    def loop(t,a,b):
        if t==0:return 0
        x=2*a if 2*a<q else xorN(n,2*a%q,p)
        return xorN(n,a if b%2==1 else 0,loop(t-1,x,b//2))
    return loop(n,a,b)

def model_gold(n,p,i,a):
    x=a
    for _ in range(i):x=model_mul(n,p,x,x)
    return model_mul(n,p,x,a)

def dotN(n,a,b):
    if n==0:return 0
    return ((a%2)*(b%2)+dotN(n-1,a//2,b//2))%2

def xor4(n,a,b,c,d):return xorN(n,xorN(n,xorN(n,a,b),c),d)

def build(n,full):
    q=2**n; p=full-q
    # Every monic irreducible factor of a reducible degree-n polynomial has
    # a factor of degree <= floor(n/2). Check every monic candidate divisor.
    assert all(rem(full,d)!=0 for j in range(1,n//2+1) for d in range(2**j,2**(j+1)))
    for a in range(q):
        for b in range(q):
            assert model_mul(n,p,a,b)==poly_mul(a,b,full)
            assert dotN(n,a,b)==(a&b).bit_count()%2
            assert xorN(n,a,b)==a^b
    print(f'n={n} modulus={full:#x}: irreducibility divisor test; {q*q} exhaustive multiplication/dot/xor comparisons PASS')
    for i in range(1,n):
        if gcd(i,n)!=1:continue
        G=[pow_poly(y,2**i+1,full) for y in range(q)]
        assert len(set(G))==q
        assert G==[model_gold(n,p,i,y) for y in range(q)]
        planes=[]
        for a,b,c in combinations(range(q),3):
            d=1^a^b^c
            if d>c and G[a]^G[b]^G[c]^G[d]==0: planes.append((a,b,c,d))
        rows=[(0,0,0,0),(0,0,0,0)]; counts=[]
        for a in range(1,q):
            for e in range(2):
                possible=[w for w in planes if all(dotN(n,a,G[y])==e for y in w)]
                assert possible
                w=possible[0]; x=tuple(model_gold(n,p,i,y) for y in w)
                assert 0<=w[0]<w[1]<w[2]<w[3]<q and xor4(n,*w)==1
                assert all(0<=v<q for v in x) and len(set(x))==4 and xor4(n,*x)==0
                assert all(dotN(n,a,v)==e for v in x)
                rows.append(w); counts.append(len(possible))
        name=f'N{n}I{i}'
        lines=[f'import GoldStrongD.Certificates.Model\n\nnamespace GoldStrongD.Certificates.{name}\n',
               'set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n',
               '/-- Row 2*a+e is a witness in Gold-preimage coordinates. Rows 0 and 1 are unused. -/\ndef rows : List Quad := [']
        lines += ['  ⟨'+','.join(map(str,w))+'⟩'+(',' if j<len(rows)-1 else '') for j,w in enumerate(rows)]
        lines += [']\n',f'''/-- A proof obligation for every coordinate hyperplane, checked using kernel reduction. -/
theorem certificate : ∀ a : Fin {q}, ∀ e : Bool,
    a.val = 0 ∨ Valid {n} {p} {i} a.val e (witnessAt rows a.val e) := by
  intro a e
  fin_cases a <;> cases e <;> decide

/-- Extract a mathematical witness; no reliance on the generator's output status. -/
theorem exists_witness (a : Fin {q}) (ha : a.val ≠ 0) (e : Bool) :
    ∃ w : Quad, Valid {n} {p} {i} a.val e w := by
  exact ⟨witnessAt rows a.val e, (certificate a e).resolve_left ha⟩

end GoldStrongD.Certificates.{name}
''']
        (DEST/f'{name}.lean').write_text('\n'.join(lines),encoding='utf-8')
        print(f'{name}: {len(planes)} planes; {len(counts)} hyperplanes; minimum={min(counts)}, maximum={max(counts)}; all explicit witnesses PASS')

if __name__=='__main__':
    build(5,0x29);build(7,0x89)
