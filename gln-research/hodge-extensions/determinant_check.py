"""Finite exact checks for the formal quadric calculation in determinant.tex."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, factorial, gcd

# Weight tuple (codimension, coefficients of x,y,z) on the 12 labels.
letters = [(k, 0, 0, 0) for k in range(6)]
for i, k in enumerate([1, 2, 2]):
    unit = tuple(int(i == j) for j in range(3))
    letters.extend([(k, *unit), (5 - k, *(-v for v in unit))])


def normalize(v):
    scale = gcd(*v)
    if not scale:
        return v
    if next(x for x in v if x) < 0:
        scale = -scale
    return tuple(x // scale for x in v)


def cross(v, w):
    a, b, c = v
    x, y, z = w
    return normalize((b*z - c*y, c*x - a*z, a*y - b*x))


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def collision_rows(words):
    buckets = defaultdict(list)
    for (codim, *coeff), n in words.items():
        buckets[codim].append((coeff, n))
    rows = Counter()
    for bucket in buckets.values():
        for v, n in bucket:
            for w, m in bucket:
                rows[normalize(tuple(x-y for x, y in zip(v,w)))] += n*m
    return rows


def compute_maxima(rows):
    # The nullspace of a best feasible set of equations has dimension >=1.
    # Extend a basis for its row span to rank two using coordinate rows
    # while keeping (1,1,1) independent. Cross products exhaust candidates.
    axes = {(1,0,0), (0,1,0), (0,0,1)}
    candidates = {cross(v,w) for v,w in combinations(set(rows) | axes, 2)}
    scores = {
        t: sum(n for v,n in rows.items() if not dot(v,t))
        for t in candidates if sum(t)
    }
    return max(scores.values()), max(n for t,n in scores.items() if not t[0])


def closed_bound(m):
    def balanced(k):
        a, r = divmod(k,3)
        return factorial(k) // (factorial(a)**(3-r) * factorial(a+1)**r)
    return 12**m * sum(comb(m,k) * 9**(m-k) * balanced(k) for k in range(m+1))


def main():
    words = Counter({(0,0,0,0): 1})
    print("m  T_m  a_m(model)  U_m  U_m(mark divisors)  closed upper bound")
    for m in range(1,5):
        new = Counter()
        for v,n in words.items():
            for w in letters:
                new[tuple(x+y for x,y in zip(v,w))] += n
        words = new
        assert sum(words.values()) == 12**m
        rows = collision_rows(words)
        frob = sum(rows.values())
        available = sum(n for v,n in rows.items() if v[2] == 0)
        full_max, marked_max = compute_maxima(rows)
        bound = closed_bound(m)
        assert available <= marked_max <= full_max <= min(frob,bound)
        if m == 1:
            assert (frob, available, full_max, marked_max) == (28,20,24,20)
        print(m, frob, available, full_max, marked_max, bound)
    print("All checks passed for the restricted system. No geometric conjecture tested.")


if __name__ == "__main__":
    main()
