"""Exact finite checks for whole.tex, including the descent in Section 8.

Only the Python standard library is needed. This is not a formalization of
global duality or an algorithm for computing Sha over quartic fields.
"""
from itertools import product
from math import gcd, isqrt


def check(ok):
    if not ok:
        raise AssertionError("finite check failed")


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def f(t):
    return t**3-4*t+10


def ev(a, x):
    return a[0]+a[1]*x+a[2]*x*x


def roots(a, p):
    return [x for x in range(p) if ev(a,x) % p == 0]


def mul(u, v):
    # In Z[x]/(x^3 - 4x + 10).
    c=[0]*5
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            c[i+j]+=x*y
    for j in (4,3):
        c[j-2]+=4*c[j]
        c[j-3]-=10*c[j]
    return tuple(c[:3])


def norm(u):
    a,b,c=u
    d,e,f=mul(u,(0,1,0))
    g,h,i=mul(u,(0,0,1))
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def legendre(x,p):
    y=pow(x,(p-1)//2,p)
    return y if y!=p-1 else -1


def descent():
    q=1297
    check(prime(q) and 36**2+1==q)
    check(4*4**3-27*10**2==-2444==-4*13*47)
    check((8*100)**2*2444<(14*9*314)**2)
    gens={2:[(-4,3,-1)],3:[],5:[(3,1,0),(5,-1,-1),(-7,3,2)],
          7:[(-1,1,0)],11:[],13:[(1,1,0),(11,4,0)]}
    for p,vs in gens.items():
        check(prime(p))
        rr=[r for r in range(p) if f(r)%p==0]
        check(all(abs(norm(v))==p for v in vs))
        check(sorted(r for v in vs for r in rr if ev(v,r)%p==0)==rr)
    print("Cubic norm and root checks below the Minkowski bound:", sorted(gens))
    rr=[505,11,781]
    check(sorted(rr)==[r for r in range(q) if f(r)%q==0])
    check(all(legendre(2*(r-s),q)==1 for r in rr for s in rr if s!=r))
    check([r for r in range(5) if f(r)%5==0]==[0,2,3])
    eps=(3,-21,-8)
    pi=[(17,-10,3),(11,-1,0),(11,9,2)]
    check([norm(v) for v in [eps]+pi]==[1,q,q,q])
    check(all(ev(v,r)%q==0 for v,r in zip(pi,rr)))
    lifts=[r+q*((-(f(r)//q)*pow(3*r*r-4,-1,q))%q) for r in rr]
    check(lifts==[1180775,1536956,646687])
    table=[]
    for r in lifts:
        check(f(r)%(q*q)==0)
        row=[]
        for v in [eps]+pi:
            value=ev(v,r)
            check(value%(q*q)!=0)
            row.append(legendre(value if value%q else value//q,q))
        table.append(row)
    check(table==[[-1,1,1,1],[1,-1,1,-1],[-1,-1,1,-1]])
    print("Root lifts and unit characters:",list(zip(lifts,table)))
    keep=[]
    for bits in product(range(2),repeat=4):
        if sum(bits[1:])%2 or any(sum(b for b,s in zip(bits,row) if s<0)%2 for row in table):
            continue
        v=(1,0,0)
        for flag,gen in zip(bits,[eps]+pi):
            if flag:
                v=mul(v,gen)
        keep.append(v)
    check(keep==[(1,0,0),(117,11,1)])
    unit_squares={tuple(a%2 for a in mul(v,v)) for v in product(range(2),repeat=3) if v[0]}
    check(unit_squares=={(1,0,0),(1,0,1)})
    check([v for v in keep if v[1]%2==0]==[(1,0,0)])
    # For 4|X, (X-2qx)/x^4=(q-X/(2x))/(5-2x);
    # 2/x = (4-x^2)/5. Clear both denominators for an integral test.
    for i in range(8):
        check(mul((5,0,0), (4*i,-2*q,0))==
              mul((0,1,0),(-10*q+8*i,0,-2*i)))
        check(( (5*q-4*i)%2,0,i%2) in unit_squares)
        check(((4*i+2)**3-16*q*q*(4*i+2)+80*q**3)%16==8)
    print("Norm-positive classes after the q-test:",keep)
    print("After the dyadic obstruction: identity alone")
    check(legendre(q,5)==-1 and q%8==1 and (5*(q+36))%8==1)
    for p,expected in [(13,[10,12]),(47,[9,36])]:
        v=[5*(q+36*r)%p for r in range(p) if (r*r-q)%p==0]
        check(sorted(v)==expected and all(legendre(x,p)==1 for x in v))
    check(5*q==6485 and 10*q==12970 and 25*q==32425)
    print("Predicted conductor and discriminant:",5*q,5**2*q**3)


def layers():
    total=0
    for p,a in [(2,5),(3,4),(5,3),(7,2)]:
        for j in range(1,a+1):
            n=p**j
            for b in range(a):
                for u in range(n):
                    if b and u%p==0:
                        continue
                    e=n//gcd(p**b,n)
                    f=n//e
                    check(e==p**max(0,j-b) and f==p**min(j,b))
                    if j<=b:
                        continue
                    check((f*u-u*p**b)%n==0)
                    for U in range(p):
                        if not b and U==u%p:
                            continue
                        R=f*U-u
                        check(gcd(R,e)==1)
                        for x in range(e):
                            for m in range(1,j-b+1):
                                check((R*x%p**m==0)==(x%p**m==0))
                        total+=1
    print("Active local slopes with unit evaluations:",total)
    for p,a,orders in [(2,2,[1,2]),(2,5,[1,2,4,5]),(3,3,[1,1,3])]:
        sizes=[]
        for j in range(a+1):
            sizes.append(p**(2*sum(max(0,j-a+c) for c in orders)))
        for j in range(1,a+1):
            check(sizes[j]//sizes[j-1]==p**(2*sum(j>a-c for c in orders)))
        print("Layer sizes for",p,orders,":",sizes)
    # A nonunit Frobenius value at a delayed prime loses full decomposition.
    check(gcd(2,2,4)>1)
    # Just checking a basis in the ambient p-torsion does not exclude C4.
    check(2%4!=0 and (2*2)%4==0 and 2%4 in {2*i%4 for i in range(4)})


def quartic():
    # An endomorphism R of (Z/8)^2 killing its 2-torsion has even entries.
    total=0
    for a,b,c,d in product(range(0,8,2),repeat=4):
        def R(v):
            x,y=v
            return (a*x+b*y)%8,(c*x+d*y)%8
        for v in product(range(8),repeat=2):
            w=R(v)
            t=R(w)
            check(all((4*x+2*y)%8==0 for x,y in zip(w,t)))
            if all(x%2==0 for x in v):
                check(all((2*x+y)%8==0 for x,y in zip(w,t)))
            total+=1
    print("Quartic norm checks over Z/8:",total)
    # Without the trivial action on the socle the norm identity can fail.
    # Take R(x,y)=(y,0), so R^2=0 and 1+R is invertible.
    Rbad=lambda v:(v[1]%8,0)
    v=(0,1)
    w=Rbad(v)
    check(Rbad((0,4))!=(0,0))
    check(any((4*x+2*y)%8!=0 for x,y in zip(w,Rbad(w))))


if __name__=="__main__":
    descent()
    layers()
    quartic()
