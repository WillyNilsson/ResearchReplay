"""Exact finite checks for counting.tex. No asymptotic is inferred from sampling."""
from fractions import Fraction
from itertools import product, combinations
from math import gcd, isqrt, factorial, prod


def check(ok):
    if not ok:
        raise AssertionError("finite check failed")


def prime(q):
    return q >= 2 and all(q % k for k in range(2,isqrt(q)+1))


def rank(rows,p):
    A=[list(row) for row in rows]
    r=0
    for j in range(len(rows[0])):
        k=next((k for k in range(r,len(A)) if A[k][j]%p),None)
        if k is None:
            continue
        A[k],A[r]=A[r],A[k]
        inv=pow(A[r][j],-1,p)
        A[r]=[x*inv%p for x in A[r]]
        for k in range(r+1,len(A)):
            u=A[k][j]
            A[k]=[(x-u*y)%p for x,y in zip(A[k],A[r])]
        r+=1
    return r


def symplectic():
    for p,m in [(2,2),(2,4),(2,6),(3,2),(3,4),(5,4)]:
        pairs=list(combinations(range(m),2))
        good=0
        for vals in product(range(p),repeat=len(pairs)):
            A=[[0]*m for j in range(m)]
            for (i,j),v in zip(pairs,vals):
                A[i][j],A[j][i]=v,(-v)%p
            r=rank(A,p)
            check(r%2==0)
            good+=r==m
        probability=Fraction(good,p**len(pairs))
        check(probability==prod(1-Fraction(1,p**(2*i-1)) for i in range(1,m//2+1)))
        print("Alternating matrix",p,m,probability)


def sl2():
    for p,a in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(5,2),(7,1)]:
        n=p**a
        total=trfree=large=0
        for u,v,w,z in product(range(n),repeat=4):
            if (u*z-v*w-1)%n:
                continue
            total+=1
            if (u+z-2)%p:
                trfree+=1
                continue
            if all(x%p==0 for x in (u-1,v,w,z-1)):
                continue
            # A primitive fixed vector is a multiple by a unit of
            # (1,x) or (x,1); try both charts directly.
            primitive=any(
                ((u-1+v*x)%n==0 and (w+(z-1)*x)%n==0)
                or (((u-1)*x+v)%n==0 and (w*x+z-1)%n==0)
                for x in range(n))
            check(primitive==((u+z-2)%n==0))
            large+=primitive
        check(total==p**(3*a-2)*(p*p-1))
        check(Fraction(trfree,total)==1-Fraction(p,p*p-1))
        check(large*n==total)
        print("Modulus, SL2 size, no fixed vector mod p, full one-line:",n,total,trfree,large)


def reduction_size(q):
    # The monic model Y^2=X^3-16X+80 at odd good q.
    roots=[0]*q
    for y in range(q):
        roots[(y*y)%q]+=1
    return 1+sum(roots[(x**3-16*x+80)%q] for x in range(q))


def local_readings(q,units,p,n):
    # Directly enumerate the cyclic group of the residue field and all
    # characters of order dividing n by their values on a generator.
    order=gcd(n,q-1)
    if order==1:
        return
    factors=[r for r in range(2,q) if (q-1)%r==0 and prime(r)]
    gen=next(x for x in range(2,q) if all(pow(x,(q-1)//r,q)!=1 for r in factors))
    req={v%q for v in units}
    positions={}
    u=1
    for j in range(q-1):
        if u in req:
            positions[u]=j
        u=u*gen%q
    values=[(n//order)*positions[v%q]%n for v in units]
    yield tuple(values[:-1]+[values[-1]%p])


def readings():
    for p,a in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(5,1)]:
        n=p**a
        S=sorted({2,13,47,p})
        extra=next(q for q in (5,7,11) if q not in S)
        units=[-1]+S+[extra]
        moduli=[n]*(len(S)+1)+[p]
        H={(0,)*len(units)}
        target=n**len(S)*p//(2 if p==2 and a>=3 else 1)
        for q in range(3,3500,2):
            if q in units or not prime(q) or (q-1)%p or reduction_size(q)%p==0:
                continue
            for v in local_readings(q,units,p,n):
                if v not in H:
                    H={tuple((x+k*y)%m for x,y,m in zip(u,v,moduli))
                       for u in H for k in range(n)}
            if len(H)==target:
                break
        check(len(H)==target)
        if p==2:
            for v in H:
                check(sum(v[units.index(b)] for b in (-1,13,47))%2==0)
                if a>=3:
                    check(v[units.index(2)]%2==0)
        check(len({v[:-1] for v in H})*p==len(H))
        print("Modulus, S reading group, with one extra mod-p reading:",n,len(H)//p,len(H))


def layer_count():
    # Test the relative dimension squeeze for one visible prime.
    trials=0
    for p in (2,3,5):
        for a in range(1,6):
            for b in range(a):
                for split in range(b+1):
                    for e in (1,2):
                        f=p**(b-split)
                        upstairs=p**split*(2 if e==2 or f>1 else 1)
                        check(upstairs>=e)
                        check((upstairs==e)==(split==0 and (e==2 or b==0)))
                        trials+=1
    print("Visible-prime decomposition tests:",trials)
    check(Fraction(1,4**2*factorial(2))*Fraction(1,2)==Fraction(1,64))
    check(Fraction(1,2)*Fraction(1,6)==Fraction(1,12))
    check(2*(1-Fraction(2,3))-1==Fraction(-1,3))


def lift_sign_and_mask():
    # c(gh) = c(g) + c(h) + chi(g) z(h) in the Heisenberg group.
    triples = fails = cases = 0
    for p in (3,5,7,11):
        def mul(g,h):
            x,y,c=g
            a,b,d=h
            return ((x+a)%p,(y+b)%p,(c+d+x*b)%p)
        for u,v,w,r in product(range(p), repeat=4):
            g=(1,u,v)
            h=(0,w,r)
            conjugate=mul(mul((p-1,(-u)%p,(u-v)%p),h),g)
            delta=(conjugate[2]-r)%p
            check(delta==(-w)%p)
            fails += delta != w
            triples += 1
    print("Cochain sign tests, failures of the former positive sign:",triples,fails)
    check(fails>0)
    # Compute phases as exact coefficients of powers of a primitive p-th root.
    for p in (2,3,5,7,11):
        for a in range(2,5):
            n=p**a
            for z in range(1,p):
                freq=[0]*p
                for m in range(1,n):
                    freq[(m*z)%p]+=1
                check(freq[0]==n//p-1)
                check(all(x==n//p for x in freq[1:]))
                check(freq[0]-freq[1]==-1 and 1<n-1)
                d=3 if p==2 else 2
                check({(i%d,i*z%p) for i in range(d*p)}
                      ==set(product(range(d),range(p))))
                cases+=1
    print("Single-radical phase and cyclic subgroup tests:",cases)


if __name__=="__main__":
    symplectic()
    sl2()
    readings()
    layer_count()
    lift_sign_and_mask()
