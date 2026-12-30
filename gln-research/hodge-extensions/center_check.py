"""Exact integer checks for center.tex and odd.tex. Python 3, no dependencies.
Finite computations do not decide existence of algebraic cycles.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd


def coeff(a, j):
    return a[j] if 0 <= j < len(a) else 0


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return out


def powers(a, m):
    out = [[1]]
    for _ in range(m):
        out.append(mul(out[-1], a))
    return out


def rank(columns):
    piv = {}
    for c in columns:
        c = dict(c)
        while c:
            i = min(c)
            if i not in piv:
                piv[i] = c
                break
            v, w = c[i], piv[i][i]
            keys = set(c) | set(piv[i])
            c = {j:w*c.get(j, 0) - v*piv[i].get(j, 0) for j in keys}
            c = {j:y for j, y in c.items() if y}
    return len(piv)


def lower(words, n):
    out = Counter()
    for w, a in words.items():
        for i, j in enumerate(w):
            if j:
                out[w[:i]+(j-1,)+w[i+1:]] += a*j*(n+1-j)
    return out


def verify_strings(n, t):
    words = list(product(range(n+1), repeat=t))
    a = Counter(map(sum, words))
    count = 0
    for i in range(n*t+1):
        cs = [{w:1} for w in words if sum(w) == i]
        for j in range(i-1, -1, -1):
            cs = [lower(c, n) for c in cs]
            assert rank(cs) == min(a[i], a[j])
            count += 1
    return count


def verify_mixed(b, M):
    n = len(b)//2
    T = [int(i % 2 == 0) for i in range(len(b))]
    U = [x-y for x, y in zip(b, T)]
    assert min(U) >= 0 and b[::-1] == b
    a, u, P = powers(T, M), powers(U, M), powers(b, M)
    seen = 0
    # Compute the signed side of (5) by appending letters independently.
    V = Counter({(0, 0):1})
    for m in range(1, M+1):
        V1 = Counter()
        for (s, y), z in V.items():
            for i, (x, v) in enumerate(zip(T, U)):
                if x:
                    V1[s+i-n, y] += x*z
                if v:
                    V1[s+i-n, y+i-n] += v*z
        V = V1
        for k in range(1, n*m+1):
            N = P[m][n*m+k]
            if not N:
                continue
            R = 0
            for t in range(m+1):
                for i, z in enumerate(u[m-t]):
                    y = i - n*(m-t)
                    A = coeff(a[t], n*t+k-y)
                    B = coeff(a[t], n*t-k-y)
                    if y <= 0:
                        assert A <= B
                    R += comb(m,t)*z*min(A, B)
            signed = sum(z*((y>0)-(y<0)) for (s,y),z in V.items() if s==k)
            assert N-R == signed and 0 <= R <= N
            seen += 1
    return seen


def divide_pos(P, a):
    # Exact division by 1+z^a.
    H = []
    for z in P:
        H.append(z - coeff(H, len(H)-a))
    assert H[-a:] == [0]*a
    return H[:-a]


def test_pairs(B, C, a, M):
    # Construct the degrees of the sources of all two-term pairs recursively
    # via (contractible x arbitrary) + (homology x contractible).
    n = len(B)//2
    assert a % 2 == 1 and B == B[::-1] and C == C[::-1]
    T = divide_pos([x-y for x, y in zip(B, C)], a)
    assert min(T) >= 0
    P, K, S = [1], [1], [0]*(1+2*n-a)
    count = 0
    for m in range(1, M+1):
        S = T[:] if m == 1 else [x+y for x, y in zip(mul(S,B), mul(K,T))]
        P, K = mul(P,B), mul(K,C)
        A = [x-y for x,y in zip(P, K)]
        L = divide_pos([x-coeff(A,i-a) for i,x in enumerate(A+[0]*a)],a)
        for r in range(m*n):
            assert L[r] == coeff(S,2*n*m-r-a)-coeff(S,r-a)
            assert abs(L[r]) <= P[r]
            count += 1
    return count


def fermat(j, M):
    d, n = j+2, j+1
    w = sum(gcd(i,d) == 1 for i in range(1,d))
    B0 = [int(i%2==0) for i in range(2*j+1)]
    B0[j] += ((d-1)**d + (-1)**d*(d-1))//d
    C0 = B0[:]
    C0[j] -= w
    B = mul(B0,[1,2,1])
    C = mul(C0,[1,2,1])
    v = Fraction(sum(x*(i-n)**2 for i,x in enumerate(B)), sum(B))
    b, c = [1], [1]
    count = 0
    for m in range(1, M+1):
        b, c = mul(b,B), mul(c,C)
        A = [x-y for x, y in zip(b,c)]
        S = divide_pos(A,1)
        D = divide_pos(S,1)
        assert D == D[::-1] and min(D) >= 0
        for r in range(n*m):
            loss = D[r]-coeff(D,r-2)
            reached = 2*(coeff(D,r-1)+coeff(D,r-2))+c[r]
            assert loss == S[r]-coeff(S,r-1) == b[r]-reached
            assert 0 <= loss <= b[r]
            count += 1
        if j==2 and m in (8,32,128):
            ratios = []
            for k in (1,2,4):
                r = m*n-k
                L = (D[r]-D[r-2])
                ratios.append(str(round(float(Fraction(2*m*L,k*b[r])*v),7)))
            print("  m =",m, "  2mv loss / k at k=1,2,4:", ", ".join(ratios))
    return count


if __name__ == '__main__':
    count = sum(verify_strings(n,t) for n in range(1,5) for t in range(5) if (n+1)**t <= 100)
    print("Explicit lowering matrices over Q:", count)
    examples = [[1,0,1],[1,2,1],[1,0,22,0,1],[1,0,1,10,1,0,1],
                [1,2,23,44,23,2,1],[1,0,2,0,4,0,2,0,1],[1,2,2,2,2,2,2,2,1]]
    print("Tate ranks vs signed counts:",sum(verify_mixed(B,12) for B in examples))
    k = 0
    for a in (1,3,5,7):
        pair = [0,1] + [0]*(a-1) + [1,0]
        B = mul(pair, [1,2,1,3,1,2,1,1,2,1,3,1,2,1])
        C = [1]*len(B)
        B = [x+y for x,y in zip(B,C)]
        k += test_pairs(B,C,a,16)
    print("Two-term tensor pair identities:", k)
    print("Fermat quartic example times an elliptic curve, rounded diagnostics")
    print("Restricted rank identities:",sum(fermat(j,128 if j==2 else 16) for j in range(2,7)))

