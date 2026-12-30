"""Check finite arithmetic in the socle-six paper using standard Python.

Checks pure powers counts, degree obstructions, and a bounded sample
for the final count. No geometric or ideal-theoretic proof is automated.
"""
from itertools import combinations_with_replacement, product
from math import comb


def box(degrees):
    return sorted(product(*(range(d) for d in degrees)))


def lowers(v):
    return {v[:i] + (x-1,) + v[i+1:] for i, x in enumerate(v) if x}


def check_cases():
    required = {
        (2, 2, 3, 3): [2],
        (2, 2, 2, 2, 2): [3],
        (2, 2, 2, 2, 3): [3, 5],
        (2, 2, 2, 2, 2, 2): [4, 7, 9, 10],
    }
    found = {}
    for m in range(4, 7):
        for degrees in combinations_with_replacement(range(2, 7), m):
            if sum(degrees)-m > 6:
                continue
            rmax = comb(m-1, 2)-degrees.count(2)
            if rmax <= 0:
                continue
            b = box(degrees)
            q = [v for v in b if sum(v) == 2]
            c = [lowers(v) for v in b if sum(v) == 3]
            growth = [sum(ds <= set(q[:h]) for ds in c) for h in range(len(q)+1)]
            found[degrees] = [len(c)-growth[-r-1] for r in range(1, rmax+1)]
            if m == 6:
                assert growth == [0, 0, 0, 1, 1, 2, 4, 4, 5, 7, 10, 10, 11, 13, 16, 20]
    assert found == required
    print("Cases and cubic counts", found)
    for r in (3, 4):
        factors = [z for z in range(r+1, 33) if 32 % z == 0]
        degree = 5*(r-1)*comb(r+4, 5)
        assert all(degree % (r*z) for z in factors)
        print("Extra quadrics", r, "matrix degree", degree, "excluded image degrees", factors)
    w, v = [0, 4, 7, 9, 10], [0, 3, 5, 6]
    for r in range(2, 5):
        assert min(w[c]+v[r-c] for c in range(1, r)) == w[r]


def check_pencils():
    total = 0
    for m in range(2, 8):
        for degrees in combinations_with_replacement(range(2, 9), m):
            caps = [x-1 for x in reversed(degrees)]
            if sum(caps) > 13:
                continue
            layers = [[] for _ in range(sum(caps)+1)]
            for v in box(degrees):
                layers[sum(v)].append(v)
            partial = [sum(caps[:i]) for i in range(m+1)]
            for d, layer in enumerate(layers):
                if len(layer) < 2:
                    continue
                p = next(i for i, t in enumerate(partial) if t >= d)
                q = next(i for i, t in enumerate(partial) if t >= d-1)
                bound = p+q
                if p >= 2 and partial[p] > d and p == q:
                    bound -= 1
                assert len(lowers(layer[0]) | lowers(layer[1])) <= bound
                total += 1
    print("Pencil counts checked", total)


if __name__ == "__main__":
    check_cases()
    check_pencils()
