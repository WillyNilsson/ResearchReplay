#!/usr/bin/env python3
"""Check the affine-torus obstruction without relying on the Lie complex.

Use order u0, h_1,...,h_m, f_1,...,f_m, u_1,...,u_m.
The dual checks apply group matrices directly. The primal checks verify
the surviving chains with and without logarithmic boundary conversion.
"""
from fractions import Fraction as Q
from math import factorial


def add(p, a, v):
    for k, x in v.items():
        z = p.get(k, 0) + a*x
        if z:
            p[k] = z
        else:
            p.pop(k, None)


def replace(t, i, j):
    if j in t:
        return {}
    s = (-1)**sum(min(i, j) < k < max(i, j) for k in t)
    return {tuple(sorted(j if k == i else k for k in t)): s}


def act(c, columns, derivation=False):
    if derivation:
        ans = {}
        for t, a in c.items():
            for i, j, b in columns:
                if i in t:
                    add(ans, a*b, replace(t, i, j))
        return ans
    # In all the group matrices and their transposes each domain basis
    # element has at most one extra term. Compute all replacements
    # using the original factors, without two successive substitutions.
    lookup = {i: (j, b) for i, j, b in columns}
    assert len(lookup) == len(columns)
    ans = {}
    for t, a in c.items():
        partial = {(): a}
        for i in t:
            out = {}
            for r, b in partial.items():
                for j, d in ([(i, 1), lookup[i]] if i in lookup else [(i, 1)]):
                    if j not in r:
                        sign = (-1)**sum(z > j for z in r)
                        add(out, 1, {tuple(sorted(r+(j,))): sign*b*d})
            partial = out
        add(ans, 1, partial)
    add(ans, -1, c)
    return ans


def check(m):
    def f(j):
        return m+j

    def u(j):
        return 2*m+j

    def gen(j):
        cols = [(0, f(j), 1), (u(j), j, 1)]
        return cols + ([(f(j), j+1, 1)] if j < m else [])

    C = {j: (0, *range(f(j), 2*m+1), *range(u(1), u(j)+1))
         for j in range(1, m+1)}
    D = {j: (0, j, *range(f(j), 2*m+1), *range(u(1), u(j)))
         for j in range(1, m+1)}
    for j in C:
        for i in D:
            dual = act({D[i]: 1}, [(y, x, a) for x, y, a in gen(j)])
            assert dual == ({C[j]: (-1)**m} if j == i else
                            {C[j]: 1} if j+1 == i else {})
            assert not act({D[i]: 1}, [(j, 0, 1)])

    expected = {D[1]: (-1)**(m+(m+1)*(m-1))}
    boundary = {}
    for j in C:
        z = (-1)**((m+1)*(m-j))
        mats = [(gen(j), z)]
        if j < m:
            mats.append(([(0, j+1, 1)], Q(z, 2)))
        for g, a in mats:
            X = list(g)
            if j < m and len(g) > 1:
                X.append((0, j+1, Q(-1, 2)))
            v = {C[j]: a}
            # Polynomial in the nilpotent derivation. Here X^5=0
            # because only u0, f_j and u_j can change.
            powers = [v]
            for _ in range(5):
                powers.append(act(powers[-1], X, True))
            assert not powers[-1]
            inv = {}
            for h, b in enumerate([1, Q(-1, 2), Q(1, 12), 0, Q(-1, 720)]):
                add(inv, b, powers[h])
            exp = {}
            for h in range(1, 5):
                add(exp, Q(1, factorial(h)), powers[h])
            assert exp == act(v, g)
            assert act(inv, g) == powers[1]
            proj = {t: c for t, c in inv.items()
                    if 0 in t and all(u(i) in t for i in C)}
            assert proj == (v if j == m else {})
            add(boundary, 1, act(inv, g))
    assert boundary == expected
    print("first obstruction verified for m =", m, flush=True)


if __name__ == "__main__":
    assert __debug__, "run with assertions enabled"
    for m in range(2, 15):
        check(m)
