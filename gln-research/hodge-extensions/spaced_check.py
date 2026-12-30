"""Exact finite checks for spaced.tex and the last section of mixed.tex.

Run with Python 3. No libraries outside the standard library are required.
The computations check representation data, not the geometric arguments.
"""
from itertools import permutations, product
from math import gcd


def dim(m, j, extra=0):
    return 0 if j == 0 else (m - j - 1 + extra) // (m // 3)


def weight(m, j):
    assert (3 * j) % m
    return 1 - 3 * j // m


def units(m):
    return [h for h in range(1, m) if gcd(h, m) == 1]


def pencil(n):
    m = 3 * n
    for extra in (0, 1):
        for j in range(1, m):
            # Count monomials by order at infinity before using the floor formula.
            assert sum(m-j-n*(b+1)-1 >= -extra for b in range(4)) == dim(m, j, extra)
        assert sum(dim(m, j, extra) for j in range(m)) == (m if extra else m-2)
    lifts = {(j, (j+u*n) % m, (j-u*n) % m) for j in range(m) for u in (-1, 1)}
    assert lifts == {p for r in range(n) for p in permutations((r, r+n, r+2*n))}
    rank = 0
    for a, b, c in lifts:
        assert sum(not j for j in (a, b, c)) <= 1
        assert dim(m, a, 1)*dim(m, b, 1)*dim(m, c, 1) == 0
        assert a or dim(m, b)*dim(m, c) == 0
        h1 = [dim(m, j)+dim(m, -j % m) for j in (a,b,c)]
        rank += h1[0]*h1[1]*h1[2]
    assert rank == 48*(n-1)
    count = 0
    for h in units(m):
        for j in range(m):
            if j % n == 0:
                continue
            w = tuple(weight(m, (h*(j+i*n)) % m) for i in range(3))
            assert sorted(w) == [-1,0,1]
            for s in (-1,1):
                sign = s if h%3 == 1 else -s
                reference = [v or sign for v in w]
                assert sum(reference) == sign
                if w[0] == 0:
                    assert sum(reference[1:]) == 0
                else:
                    assert w[0]+sum(reference[1:]) == sign
                count += 1
    return count


def rank_mod(rows, p):
    b = {}
    for row in rows:
        a = list(row)
        for k,r in b.items():
            if a[k]:
                a = [(x-a[k]*y) % p for x,y in zip(a,r)]
        k = next((i for i,x in enumerate(a) if x),None)
        if k is not None:
            v = pow(a[k],-1,p)
            b[k] = [x*v % p for x in a]
    return len(b)


def tower(s):
    m = 3**s
    C = list(range(1,m,3))
    assert {pow(4,i,m) for i in range(len(C))} == set(C)
    T = [1,1+m//3,1+2*(m//3)]
    split = {j for j in C if not weight(m,j)}
    assert [h for h in C if {h*j % m for j in split} == split] == [1]
    assert all(sum(weight(m,h*j%m) for h in T) == 0 for j in C)
    # Modular rank is a lower bound over Q. Coset sums give the opposite bound.
    r = rank_mod(([weight(m,h*j%m) for j in C] for h in C),1009)
    assert r == 2*len(C)//3
    return r


def examples():
    for m in (7,14,9,18):
        # The determinant's sign at every real embedding.  x+2 is positive,
        # x+1 is negative exactly in the open middle third.
        assert sum(not weight(m,h) for h in units(m)) == 2
    for d,a,e,b in [(7,1,14,3),(9,1,18,5)]:
        u = [weight(d,h*a%d) for h in units(e)]
        v = [weight(e,h*b%e) for h in units(e)]
        assert list(map(abs,u)) == list(map(abs,v))
        if d==7:
            assert u!=v and u!=[-x for x in v]
        else:
            assert u==v
        print("Signatures",d,e,u,v)
    for A,B,C,D in product(range(16), repeat=4):
        if A+C!=B+D:
            continue
        b=A+B-C-D
        assert b % 2 == 0
        assert A-D == B-C == b//2
        assert [max(0,k) for k in (A-D,B-C,C-B,D-A)] == (
            [b//2,b//2,0,0] if b>=0 else [0,0,-b//2,-b//2])


if __name__ == "__main__":
    print("Pencils, all multiples of 3 from 6 to 144. Signed reference tests:",
          sum(pencil(n) for n in range(2,49)))
    print("Tower correlation ranks in degrees 9 through 729:",
          [tower(s) for s in range(2,7)])
    examples()
    print("All checks passed.")

