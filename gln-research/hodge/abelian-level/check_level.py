"""Finite checks for the abelian realization draft, Python 3.10+.

These test discrete calculations, not theorems about Hodge groups,
polarizations, or algebraic cycles.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction


@lru_cache(None)
def H(x, y):
    if min(x, y) < 2:
        return 0
    return max(min(i*s, (x-i)*(y-s)) for i in range(x+1) for s in range(y+1))


def rate(y):
    return Fraction(y*y//4, y)


def cut_test():
    count = 0
    for X in range(1, 13):
        for N in range(8):
            for xs in combinations_with_replacement(range(X+1), N):
                count += 1
                bound = H(X, N+1)
                for k in range(N+1):
                    p, q = sum(xs[:k]), (N-k)*X - sum(xs[k:])
                    if max(p, q) <= bound and 2*(p+q) <= N*X:
                        break
                else:
                    raise AssertionError((X, xs))
    print("Balanced splits", count)


def cost(w, p=2, cm=0):
    # Active standard exponents +1 (p times) and -1. Additional CM
    # scalar cm. Minimize over translations on a finite interval
    # containing all breakpoints.
    d = len(w)
    vals = [sum(abs(a-z) for a in w) + abs((2*p-d)*z + cm)
            for z in range(-2-max(map(abs, w))-abs(cm),
                           3+max(map(abs, w))+abs(cm))]
    return min(vals)


def level(w, p=2, cm=0):
    return max(2*sum(w[:p])-sum(w)+cm, sum(w)-2*sum(w[-p:])-cm)


def check_lower():
    # Directly enumerate the optimizing translations and take the
    # largest minimum over repeated exterior weights in the d=g-1 case.
    count = 0
    for g in range(7, 24):
        d = g-1
        for t, e in product(range(1, 9), (0, 1)):
            vals = []
            for j in range(2, d-1):
                w = [t+e]+[t]*(j-1)+[0]*(d-j)
                cm = (j-2)*t
                assert level(w, cm=cm) == 2*t+e
                vals.append(cost(w, cm=cm))
                count += 1
            assert max(vals) == 2*t+e+2*H(d-4, t+1)
    print("CM-corrected linear examples", count)


def check_one_vertex():
    count = 0
    for d in range(6, 12):
        for rev in combinations_with_replacement(range(-2, 3), d):
            w = tuple(reversed(rev))
            for p in range(2, d//2+1):
                r = level(w, p)
                assert r <= cost(w, p) <= r+2*H(d-4, r//2)
                count += 1
    print("Full-dimension linear weights", count)


def check_cliques():
    # Unlabelled weights in {0,1,2,3} test the replicated-graph
    # coloring and the activity test on all four-vertex graphs.
    pairs = list(combinations(range(4), 2))
    sub = [set(j for j in range(4) if (s >> j) & 1) for s in range(16)]
    count = 0
    for bits in range(64):
        edges = [set(x) for i, x in enumerate(pairs) if (bits >> i) & 1]
        independent = [S for S in sub if S and all(not edge <= S for edge in edges)]
        cliques = [S for S in sub if all(set(x) in edges for x in combinations(S, 2))]

        @lru_cache(None)
        def chi(w):
            if not any(w):
                return 0
            return 1+min(chi(tuple(t-int(i in S) for i, t in enumerate(w)))
                         for S in independent if all(w[i] for i in S))

        colors = chi((1, 1, 1, 1))
        for w in product(range(4), repeat=4):
            count += 1
            r = max(sum(w[i] for i in S) for S in cliques)
            assert chi(w) == r  # All graphs on at most four vertices are perfect.
            assert chi(w) <= r+(r//2)*max(colors-2, 0)
    print("Graph and weight pairs", count)


def check_bounds():
    for x, y in product(range(1, 85), repeat=2):
        assert (x-1)*rate(y) <= H(x, y) <= x*rate(y)
    for X, t in product(range(3, 64), range(1, 50)):
        assert (X*((3*t+1)//2+2))//4-1 <= H(2*X-1, t+1)
    for g, t in product(range(1, 85), range(1, 50)):
        n = g//2
        B = max(H(g-4, t), H(g-5, t+1))
        C = max(0, (t*(n-2)+1)//2)
        if g % 2 or t % 2 == 0:
            assert B >= C
        if g >= 7:
            assert max(B, C) <= t*((g-5)//2)
        if t == 1:
            upper = max(B, C - int(g % 4 == 2 and n >= 3))
            assert 2+2*upper == 2*max(1, (g-1)//2-1)
    print("Rounding and dimension inequalities passed")


if __name__ == "__main__":
    cut_test()
    check_lower()
    check_one_vertex()
    check_cliques()
    check_bounds()
