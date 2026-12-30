"""Small exact checks for the quintic proof. No Hodge conjecture by enumeration."""
from fractions import Fraction
from itertools import permutations, product


def rank(rows):
    a = [list(map(Fraction, r)) for r in rows]
    r = 0
    for j in range(len(a[0])):
        pivot = next((k for k in range(r, len(a)) if a[k][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        a[r] = [x / a[r][j] for x in a[r]]
        for k in range(len(a)):
            if k != r:
                a[k] = [x-a[k][j]*y for x,y in zip(a[k],a[r])]
        r += 1
    return r


def coeffs(p, i):
    # v = sum v_j (e_j - e_last), evaluated at the inverse translate of i
    return [int(p[j] == i) - int(p[-1] == i) for j in range(len(p)-1)]


def check():
    assert __debug__
    for s in (1,2,3):
        pure = (0,0,1,1)
        w = (0,1,s-1,s)
        assert tuple(u+(3-s)*v for u,v in zip(w,pure)) == (0,1,2,3)
    fermat = [tuple(a*x%5 for x in (2,4,-1)) for a in range(1,5)]
    assert [sum(t) for t in fermat] == [10,10,5,5]
    print("Holomorphic dimensions checked. Fermat labels for L =",fermat)
    groups = {
        "C2":list(permutations(range(2))),
        "C3":[(0,1,2),(1,2,0),(2,0,1)],
        "S3":list(permutations(range(3))),
    }
    for name,G in groups.items():
        d = len(G[0])-1
        for t in range(1,d+2):
            rows = [sum((coeffs(p,i) for i in range(t)),[]) for p in G]
            got = rank(rows)
            print(name, "marked rows =",t,"rank =",got,"nullity =",t*d-got)
            assert got == (d*min(t,2) if name=="S3" else d)
            if t==d+1:
                assert all(not sum(row[j::d]) for row in rows for j in range(d))
    # In S3 the two-letter sign quotient shares a splitting field with
    # the standard plane but its matrix coefficients remain independent.
    G = groups["S3"]
    sign = lambda p: (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
    rows = [[1,sign(p)] + coeffs(p,0)+coeffs(p,1) for p in G]
    assert rank(rows)==6
    print("Constant, sign and two standard rows have full rank 6.")
    # Independent actions, also with a C3 factor.
    assert rank([r+coeffs(q,0) for r,q in product(rows,groups['C3'])])==8
    print("Independent C3 factor adds two dimensions.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
