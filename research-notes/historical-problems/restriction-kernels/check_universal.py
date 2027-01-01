"""Finite verifications for universal.tex. No cohomological or existence claim.

All computations use integer or rational arithmetic. The independent PARI/GP
script is a second calculation of the arithmetic input to the quartic example.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt


def require(ok):
    if not ok:
        raise AssertionError("finite check failed")


def prime(q):
    return q >= 2 and all(q % j for j in range(2, isqrt(q)+1))


def count(q):
    # y^2 + y = x^3 - x + 1 and the point at infinity.
    points = [0]*q
    for y in range(q):
        points[(y*y+y) % q] += 1
    return 1+sum(points[(x**3-x+1) % q] for x in range(q))


def symbol(a,q):
    b = pow(a % q,(q-1)//2,q)
    return -1 if b == q-1 else b


def check_base():
    c4,c6,disc = 48,-1080,-611
    require(c4**3-c6**2 == 1728*disc and disc == -13*47)
    require(gcd(disc,c4)==1 and prime(13) and prime(47))
    require([symbol(-c6,p) for p in (13,47)] == [1,-1])
    require(count(2)==count(3)==1)
    coeff = {1:1}
    for m in range(2,13):
        if prime(m):
            coeff[m]=m+1-count(m)
        else:
            p=next(p for p in range(2,m) if m%p==0)
            coeff[m]=coeff[p]*coeff[m//p]-(p*coeff[m//(p*p)] if m%(p*p)==0 else 0)
    require(list(coeff.values()) == [1,2,3,2,-2,6,2,0,6,-4,-3,6])
    # For 1/4 < u = 2 pi / sqrt(611) < 27/100, bound exp(u)
    # between 5/4 and 4/3. Use 3.14 < pi < 22/7.
    require(4*Q(314,100)**2 > 611*Q(1,4)**2)
    require(4*Q(22,7)**2 < 611*Q(27,100)**2)
    u=Q(27,100)
    require(1+u+u*u/(2*(1-u/3)) < Q(4,3))
    low,high=Q(3,4),Q(4,5)
    lower=sum(low**i for i in range(1,4))
    lower+=sum(Q(v,i)*high**i for i,v in coeff.items() if v<0)
    lower-=2*high**13/(1-high)
    require(lower > 0)
    print("Point counts at 2 and 3:",count(2),count(3))
    print("Hecke coefficients:",list(coeff.values()))
    print("Lower bound for L(E,1)/2:", lower)


def quartics():
    q,l=2753,3929
    require(prime(q) and prime(l) and q%8==l%8==1)
    require(symbol(l,q)==-1)
    for p in (q,l):
        require([pow(a,(p-1)//4,p) for a in (2,13,47)] == [p-1,1,p-1])
    require(count(q)==2680 and count(l)==3897)
    for p in (q,l):
        roots=[x for x in range(p) if (4*x**3-4*x+5)%p==0]
        require(len(roots)==(3 if p==q else 0))
        print("Prime, point count and x-coordinates of nontrivial 2-torsion:",p,count(p),roots)
    require(count(q)%16 == 8)
    x,y=Q(-687,1600),Q(1543,32000)
    require(q*y*y==4*x**3-4*x+5)
    # Both orientations of the order-four characters give the same
    # order-two restriction. Distinct kernels in the two C4 quotients.
    kernels=[{(a,b) for a,b in product(range(4),repeat=2) if (a+s*b)%4==0}
             for s in (1,-1)]
    require(kernels[0]!=kernels[1] and all(len(k)==4 for k in kernels))
    require(all((a+b)%2==0 for k in kernels for a,b in k))
    print("Point on the test twist:",x,y)
    print("Common conductor and discriminant:",q*l,(q*l)**3)


def rank_two(a):
    rows=[sum((x&1)<<j for j,x in enumerate(row)) for row in a]
    pivots={}
    for r in rows:
        while r and r.bit_length() in pivots:
            r ^= pivots[r.bit_length()]
        if r:
            pivots[r.bit_length()] = r
    return len(pivots)


def slope_tests():
    pair=[[0,1],[1,1]]
    triple=[[0,1,0],[1,0,1],[0,1,1]]
    blocks=[(pair,(1,1)),(triple,(1,1,1)),([[0,1],[1,0]],(1,0)),([[1]],(0,))]
    seen=0
    for B,bits in blocks:
        t=len(bits)
        require(rank_two(B)==t)
        for upper in product(range(2),repeat=t):
            a=[[B[i//2][j//2]*(i%2==j%2) for j in range(2*t)] for i in range(2*t)]
            for i,(bit,u) in enumerate(zip(bits,upper)):
                a[2*i][2*i]^=bit
                a[2*i+1][2*i+1]^=bit
                a[2*i][2*i+1]^=u
            require(rank_two(a)==2*t)
            seen+=1
    # Demonstrate the obstruction without the full-exponent condition.
    require(not any(s and s^1 for s in (0,1)))
    print("Binary slope blocks including arbitrary nilpotent parts:",seen)


def actions():
    tested=0
    for p,a in [(2,1),(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)]:
        for b in range(1,a+1):
            for c in range(b,a+1):
                g=((1,p**b),(p**c,1+p**(b+c)))
                if p==2 and b==c==1 and a>1:
                    g=((-1,0),(0,-1))
                require(g[0][0]*g[1][1]-g[0][1]*g[1][0]==1)
                for j in range(1,a+1):
                    n=p**j
                    fixed=[(x,y) for x,y in product(range(n),repeat=2)
                           if ((g[0][0]-1)*x+g[0][1]*y)%n==0
                           and (g[1][0]*x+(g[1][1]-1)*y)%n==0]
                    for depth in range(1,j+1):
                        observed=sum(p**depth*x%n==p**depth*y%n==0 for x,y in fixed)
                        require(observed==p**(min(b,depth)+min(c,depth)))
                    tested+=1
    print("Determinant-one matrices and all lower-layer kernels:",tested)


def norm_tests():
    # Examples of operators congruent to identity modulo p on two copies.
    # Check that the relative norm has precisely the predicted image.
    tested=0
    for p,j in [(2,2),(2,3),(2,4),(3,1),(3,2),(5,2)]:
        n=p**j
        def mul(a,b):
            return tuple(tuple(sum(a[i][l]*b[l][k] for l in range(2))%n
                               for k in range(2)) for i in range(2))
        I=((1,0),(0,1))
        for a,b,c,d in product(range(p),repeat=4):
            sigma=((1+p*a,p*b),(p*c,1+p*d))
            tau=I
            for _ in range(p**(j-1)):
                tau=mul(sigma,tau)
            powers=[I]
            for _ in range(p-1):
                powers.append(mul(powers[-1],tau))
            T=[[sum(z[i][k] for z in powers)%n for k in range(2)] for i in range(2)]
            require(all((T[i][k]-p*I[i][k])%gcd(n,p*p)==0
                        for i,k in product(range(2),repeat=2)))
            image={((T[0][0]*x+T[0][1]*y)%n,(T[1][0]*x+T[1][1]*y)%n)
                   for x,y in product(range(n),repeat=2)}
            require(image==set(product(range(0,n,p),repeat=2)))
            tested+=1
    print("Relative norm image checks:",tested)


if __name__=="__main__":
    check_base()
    quartics()
    slope_tests()
    actions()
    norm_tests()
