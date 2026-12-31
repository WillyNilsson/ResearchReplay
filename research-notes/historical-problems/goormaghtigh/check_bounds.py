"""Independent check of the integer rank comparisons in justin, Formula/explicit.md.

Input is the author's ancillary Formula directory. Reads ONLY CSV trace and bound data.
Python >= 3.10, sympy. No floating-point geometric or analytic tests.
"""
from pathlib import Path
from math import gcd, factorial, isqrt, prod
from fractions import Fraction as Q
import csv, sys
import sympy as sy

B=10**28
def down(x): return x.numerator//x.denominator
def up(x): return -down(-x)

def log12(n,d):
    assert d<=n<=2*d and d>0
    a,b=n-d,n+d
    # positive atanh series through power 67, 34 floors, tail less than 1/B
    assert 18*B < 8*69*3**69
    y=sum((2*B*a**k)//(k*b**k) for k in range(1,69,2))
    return y,y+35
ln2=log12(2,1)
def log(n,d=1):
    assert n>=d>0
    j=(n//d).bit_length()-1
    x,y=log12(n,d<<j)
    return x+j*ln2[0],y+j*ln2[1]

def atan(a,L):
    return sum(Q((-1)**j,(2*j+1)*a**(2*j+1)) for j in range(L))

def coeffs(c):
    w=[sum(x*y for x,y in zip(c,c[i:])) for i in range(len(c)+1)]
    assert all(x>=y>=0 for x,y in zip(w,w[1:]))
    return w
c=[57,79,90,98,100,98,96,98,100,98,90,79,57]
w=coeffs(c)
assert sum(c)**2==1299600
def fb(t):
    m,u=divmod(t,B)
    if m>=len(c): return 0
    return (B-u)*w[m]+u*w[m+1]

def arch():
    # Machin and alternating series
    L=down(B*(16*atan(5,32)-4*atan(239,33)))
    U=up(B*(16*atan(5,33)-4*atan(239,32)))
    D=down(B*sum(Q((-1)**k,factorial(k)) for k in range(52)))
    E=up(B*sum(Q((-1)**k,factorial(k)) for k in range(53)))
    assert 0<D<E<B//2 and E**13*442413 < B**13 < D**13*442414
    n=100000
    K=sum(B//j for j in range(1,n+1))-log(n)[1]-B//(2*n)+log(2*L,B)[0]
    assert K>24150927*(B//10**7)
    def li(t,lower):
        if t==0:
            return (L*L)//(6*B) if lower else (U*U)//(6*B)+1
        z=D if lower else E
        # The omitted 101st and later terms total < 2^-100. Each floor costs < 1 unit.
        assert B<2**100
        return sum(z**(t*j)//(B**(t*j-1)*j*j) for j in range(1,101))+(0 if lower else 101)
    I=sum((w[i]-w[i+1])*(li(i,False)-li(i+1,True)) for i in range(len(c)))
    assert I<8042894809*(B//10**6)
    return K,I

# Use the discriminant of the actual polynomial and an exact symbolic resultant.
x,T=sy.symbols("x T")
R={k:sum(x**i for i in range(k)) for k in range(4,23)}
delta={k:sy.discriminant(r-T,x) for k,r in R.items()}
deduct={(8,4):(2,6),(12,4):(2,11),(14,4):(2,6),(8,6):(2,10),(9,6):(3,5),(10,6):(2,8)}
def conductor(m,n):
    D=abs(int(sy.resultant(delta[m],delta[n],T)))
    assert D!=0 and gcd((m-1)*(n-1),D)==1
    Z=D
    for p in (2,3,5):
        if gcd(m,n)%p==0:
            while Z%p==0:Z//=p
    assert gcd(Z,m*n)==1
    p,b=deduct.get((m,n),(1,0))
    assert D%(p**b)==0
    return D,D//(p**b)

# Factorization only supplies candidates. Recursively prove that each
# listed factor is prime and apply Lucas' converse to Fermat's theorem.
from functools import lru_cache

@lru_cache(maxsize=None)
def certprime(t):
    if t<10000:
        assert t>=2 and all(t%i for i in range(2,isqrt(t)+1))
        return
    F={int(p):int(e) for p,e in sy.factorint(t-1).items()}
    assert prod(p**e for p,e in F.items()) == t-1
    for p,e in F.items():
        assert 1<p<t and e>0
        certprime(p)
    for a in range(2,10000):
        assert pow(a,t-1,t)==1
        if all(gcd(pow(a,(t-1)//p,t)-1,t)==1 for p in F):
            return
    raise AssertionError(t)

def root12():
    primes=[23,487,744547,296562403302019906868318345857430770417]
    assert prod(primes)==conductor(12,5)[0]
    signs=[]
    for p in primes:
        certprime(p)
        z=sy.gcd(sy.Poly(delta[5],T,modulus=p),sy.Poly(delta[12],T,modulus=p)).monic()
        assert z.degree()==1
        t=(-int(z.TC()))%p
        d=1
        for k in (5,12):
            r=sy.gcd(sy.Poly(R[k]-t,x,modulus=p),sy.Poly(R[k].diff(x),x,modulus=p)).monic()
            assert r.degree()==1
            d=d*int(R[k].diff(x,2).subs(x,-int(r.TC())))%p
        assert d!=0
        split=pow(d,(p-1)//2,p)==1
        signs.append(-1 if split else 1)
    assert signs==[1,-1,1,1] and (-1)**15*prod(signs)==1
    print("Finite local signs at (12,5)",signs,"global +1")

def main(formula):
    K,I=arch()
    root12()
    with (formula/'bounds.csv').open() as f:
        rows=list(csv.DictReader(f))
    with (formula/'traces.csv').open() as f:
        data=csv.reader(f)
        assert next(data)==['p','k','q']+['a_'+r['n']+'_'+r['m'] for r in rows]
        sums=[0]*len(rows)
        count=0
        for line in data:
            p,k,q,*v=map(int,line)
            if q>442413:break
            assert p**k==q
            count+=1
            lo,hi=log(p)
            a,b=lo*fb(k*hi),hi*fb(k*lo)
            for i,t in enumerate(v):sums[i]+=2*t*(a if t>0 else b)//(q*B)
    assert count==37308
    print("Prime powers used",count)
    print("m n g rank(raw upper, rounded up in millionths) author_upper")
    for r,A in zip(rows,sums):
        m,n,g=(int(r[x]) for x in ('m','n','genus'))
        assert 2*g==(m-2)*(n-2) and gcd(m-1,n-1)==1
        D,H=conductor(m,n)
        assert D==int(r['discriminant']) and H==int(r['conductor_bound'])
        total=w[0]*(log(H)[1]-2*g*K)+2*g*I-A
        result=up(Q(10**6*total,B*sum(c)**2))
        u=int(r['analytic_micro'])
        print(m,n,g,result,u,flush=True)
        assert result<=u
if __name__=="__main__":
    assert __debug__
    main(Path(sys.argv[1]))
