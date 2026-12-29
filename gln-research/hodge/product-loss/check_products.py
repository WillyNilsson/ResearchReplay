"""Finite models for products.tex. Only Python's standard library is needed."""
from itertools import product
from math import comb


def polynomial_check(c):
    # Coefficients of P=(1+X)^c times the truncated reciprocal.
    p = [0] * (2*c)
    for i, j in product(range(c+1), range(c)):
        p[i+j] += comb(c, i) * (-1)**j * comb(c+j-1, j)
    assert p[:c] == [1]+[0]*(c-1)
    reduced = sum((-1)**(j-c) * p[j] for j in range(c, 2*c))
    assert reduced == (-1)**(c+1)
    # Poincare polynomials of smooth and central fibers and extra columns.
    def add(entries):
        result = [0] * (2*c)
        for k in entries:
            result[k] += 1
        return result
    general = add(i+j for i in range(c+1) for j in range(c))
    central = add(i+j+1 for i in range(c) for j in range(c))
    assert [a+1-b for a,b in zip(central,general)] == [0]*c+[1]*c
    # Unimodularity in complementary ordered positions.
    for a, j in product(range(c+1), range(c)):
        for b in range(c+1):
            k = a+j-b
            if 0 <= k < c and j > k:
                assert j + (c-1-k) >= c
        assert j + (c-1-j) == c-1 and a + (c-a) == c


def direction_check(c, p):
    # First nonzero entry gives a triangular minor in the row shifts.
    trials = 0
    for start in range(c):
        for tail in product(range(p), repeat=c-1-start):
            n = (0,)*start + (1,) + tail
            for shift in range(c):
                row = (0,)*shift + n + (0,)*(c-1-shift)
                assert row[start+shift] == 1 and not any(row[:start+shift])
            trials += 1
    assert trials == (p**c-1)//(p-1)
    return trials


def dimension_check():
    triples = pairs = 0
    for b, r in product(range(19), range(23)):
        A, B, C = min(b,r//2), max(0,min(b-1,r//2)), max(0,min(b-2,r//2-1))
        for g, s in product(range(A+1), repeat=2):
            possible = (s <= g or s <= B) and (g <= s or g <= C)
            need_b = max(g,s) + (1 if s>g else 2 if g>s else 0)
            need_r = max(g,s)*2 + (2 if g>s else 0)
            assert possible == (need_b <= b and need_r <= r)
            pairs += int(possible)
        for i in range(2*r):
            for j in range(2*r-i):
                for k in range(2*r-i-j):
                    e = 2*r-i-j-k
                    if min(i,j,k,b) < e:
                        continue
                    assert e <= A
                    if e < b:
                        assert e <= B
                    if min(i,j,k,b-1) > e:
                        assert e <= C
                    triples += 1
    return pairs, triples


def coefficient_check():
    n = 0
    for c in range(1, 25):
        for s, t, u in product([0,c], repeat=3):
            if s == t == u == c:
                continue
            # 2v action on coefficients, reduced by 2c in the Gysin case.
            assert s+t-u-(2*c if (s or t) and not u else 0) <= 0
            n += 1
        for a,b,q in product(range(c),range(c),range(3)):
            # Normalized change plus q-level per power.
            gain = 3*c-2-(c+2*a)-(c+2*b)+(1+a+b)*q
            assert gain <= c-2+q
            if a == b == 0:
                assert gain == c-2+q
            n += 1
    return n


if __name__ == "__main__":
    for c in range(1, 65):
        polynomial_check(c)
    print("64 reciprocal and fiber polynomial checks")
    print(sum(direction_check(c, p) for p in (2,3,5) for c in range(1,8)), "directions")
    print(*dimension_check(), "feasible pairs and positive gap tests")
    print(coefficient_check(), "column index tests")
