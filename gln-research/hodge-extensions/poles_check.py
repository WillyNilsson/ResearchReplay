"""Finite exact checks for the two Catalan gluing examples from poles.tex."""
from math import comb
from fractions import Fraction


def cat(i):
    return comb(2 * i, i) // (i + 1)


def rank(rows, p):
    if not rows:
        return 0
    M = [[x % p if p else Fraction(x) for x in row] for row in rows]
    r = 0
    for j in range(len(M[0])):
        found = next((i for i in range(r, len(M)) if M[i][j]), None)
        if found is None:
            continue
        M[r], M[found] = M[found], M[r]
        h = pow(M[r][j], -1, p) if p else 1/M[r][j]
        M[r] = [x*h % p if p else x*h for x in M[r]]
        for i in range(r+1, len(M)):
            v = M[i][j]
            if v:
                M[i] = [((x-v*y) % p if p else x-v*y) for x, y in zip(M[i], M[r])]
        r += 1
        if r == len(M):
            break
    return r


def one_axis(N, p):
    total = 0
    for a in range(N-1):
        for b in range(N-1):
            M = [[cat(s-l-1) for l in range(1+min(a,b))] for s in range(max(a,b)+1, N)]
            total += rank(M, p)-rank([row[1:] for row in M], p)
    return total


def separated(N, p):
    total = 0
    for s in range(N-2):
        J = [(i,j) for i in range(s+1) for j in range(s+1-i)]
        K = [(a,b) for a in range(N-s-2) for b in range(N-s-2-a)]
        M = [[cat(a+i)*cat(b+j) for i,j in J] for a,b in K]
        tail = [[v for v,(i,j) in zip(row,J) if i+j<s] for row in M]
        total += rank(M,p)-rank(tail,p)
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    for p in (0, 2, 3, 5, 7, 11):
        a = [one_axis(n,p) for n in range(1,18)]
        b = [separated(n,p) for n in range(3,14)]
        for n,v in enumerate(a,1):
            assert (n//2)**2 <= v <= (n-1)**2
            if not p:
                assert v == n*(n-1)//2
        for n,v in enumerate(b,3):
            assert v == comb((n+1)//2,2)
        print(f'char={p}  first N=1..17  {a}')
        print(f'char={p}  separated N=3..13  {b}')
