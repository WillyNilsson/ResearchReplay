"""Small exact checks for bridge.tex. No geometric claims are mechanically proved."""
from fractions import Fraction as Q
from math import comb
from itertools import product

def choose(n, i):
    return comb(n, i) if 0 <= i <= n else 0

def rank(rows):
    a = [list(map(Q, row)) for row in rows]
    if not a:
        return 0
    k = 0
    for j in range(len(a[0])):
        p = next((p for p in range(k, len(a)) if a[p][j]), None)
        if p is None:
            continue
        a[k], a[p] = a[p], a[k]
        for r in range(k + 1, len(a)):
            q = a[r][j] / a[k][j]
            for t in range(j, len(a[0])):
                a[r][t] -= q * a[k][t]
        k += 1
    return k

# Dual off-centre strings with parity-correct Poincare transpose.
def witness(n, b, a):
    p = b % 2
    d = a + 1
    labels = [(side, j) for side in [0, 1] for j in range(d)]
    def degree(u):
        s, j = u
        return (b if s == 0 else 2*n-b-2*a) + 2*j
    def dual(u):
        s, j = u
        return (1-s, a-j)
    def T(u):
        return 1-2*u[0]
    def Z(u):
        return (-1)**(degree(u)//2)*T(u)
    assert all(degree(dual(u)) == 2*n-degree(u) for u in labels)
    assert all(T(dual(u)) == -T(u) and T(u)**3 == T(u) for u in labels)
    for s, j in labels:
        if j < a:
            assert T((s,j)) == T((s,j+1)) and Z((s,j)) == -Z((s,j+1))
    trace = sum((-1)**degree(u)*(degree(u)-n)*T(u) for u in labels)
    signed = (-1)**n*sum((-1)**degree(u)*Z(dual(u))*Z(u) for u in labels)
    assert trace == 2*(-1)**p*d*(b+a-n) != 0
    assert signed == -2*d

def example():
    # A basis element (a,b) denotes L^a u^b.
    def mul(x, y):
        if x is None or y is None:
            return None
        a, b = x[0]+y[0], x[1]+y[1]
        a += 4*(b//2)
        b %= 2
        return (a,b) if a <= 6-4*b else None
    h = [(a,b) for b in (0,1) for a in range(7-4*b)]
    A = [v for v in h if v != (0,1)]
    for x, y, z in product(h,repeat=3):
        assert mul(mul(x,y),z) == mul(x,mul(y,z))
    for base in [h,A]:
        assert all(mul(x,y) in base+[None] for x,y in product(base,repeat=2))
    def rad(base):
        return [v for v in base if not any(mul(v,w)==(6,0) for w in base)]
    assert not rad(h) and rad(A)==[(2,1)]
    num = [v for v in A if v not in rad(A)]
    for base in (h,num):
        for i in range(4):
            degrees = lambda k: {v for v in base if v[0]+2*v[1]==k}
            assert {mul(v,(6-2*i,0)) for v in degrees(i)} == degrees(6-i)
    x = (1,1)
    assert mul(x,(1,0)) in rad(A) and mul(x,x)==(6,0)

def block(n, i, j, l):
    # A balanced radical string starts in codimension j < i.
    # Columns and rows indexed by powers z^b and z^(l-a) respectively.
    k = n-2*i
    m = i-j
    e = l+k
    C = choose(e,l)
    M = [[choose(e,l-a-b) for b in range(m+1)] for a in range(m+1)]
    assert rank(M)==m+1
    # Compare D L^k x to h^e x / C in the formal polynomial expansion.
    coeff = [(-1)**a-Q(choose(e,l-a),C) for a in range(i+1)]
    assert coeff[0]==0
    assert all(k+a >= k+1 for a in range(1,i+1) if coeff[a])


# Recover determinant coefficients from traces of formal Weil-weight blocks.
# q is a square here so that all example eigenvalues can be chosen integral.
def determinant_test():
    count = 0
    for n in range(1,13):
        for b in range(0,n+1):
            for a in range(0,n-b+1):
                low = [b+2*j for j in range(a+1)]
                high = [2*n-j for j in low]
                for degrees in (low,high,low+high):
                    r = len(degrees)
                    eigenvalues = [(-1)**j*3**w for j,w in enumerate(degrees)]
                    power = [sum(x**k for x in eigenvalues) for k in range(r+1)]
                    d = [1]
                    for k in range(1,r+1):
                        val = -sum(d[k-j]*power[j] for j in range(1,k+1))
                        assert val % k == 0
                        d.append(val//k)
                    assert d[-1]**2 == 9**sum(degrees)
                    assert (d[-1]**2 % 9**(n*r) == 0) == (sum(degrees)>=n*r)
                    count += 1
    return count

def main():
    example()
    nw=nb=0
    for n in range(1,23):
        for b in range(n):
            for a in range(n-b):
                witness(n,b,a)
                nw+=1
        for i in range(1,n//2+1):
            for j in range(i):
                for l in (n+1, 2*n+3):
                    block(n,i,j,l)
                    nb+=1
    print('Formal ring with wrong numerical sign: verified')
    print('Dual off-centre string pairs:',nw)
    print('Invertible correction blocks:',nb)
    print('Formal Frobenius determinant tests:',determinant_test())
    print('Exact arithmetic only. No test establishes existence or nonexistence of a geometric counterexample.')

if __name__ == '__main__':
    main()
