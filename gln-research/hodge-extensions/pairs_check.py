#!/usr/bin/env python3
"""Exhaustive tests of the local inverse lemma in dimension two over F_3.
These model product closure, dual detection and the eigenspace reduction.
They do not model algebraic cycles.
"""
from functools import lru_cache
from itertools import product

p = 3
V = list(product(range(p), repeat=2))
E = list(product(range(p), repeat=4))
o = (0, 0)
I = (1, 0, 0, 1)


def add(a, b, t=1):
    return tuple((x+t*y) % p for x, y in zip(a, b))


def dot(v, w):
    return (v[0]*w[0]+v[1]*w[1]) % p


def span(B):
    z = {o}
    for v in B:
        if v not in z:
            z = {add(w, v, t) for w in z for t in range(p)}
    return frozenset(z)


@lru_cache(None)
def act(A, v):
    return dot(A[:2], v), dot(A[2:], v)


@lru_cache(None)
def mul(A, B):
    a, c = act(A, (B[0], B[2]))
    b, d = act(A, (B[1], B[3]))
    return a, b, c, d


def subspaces(space):
    zero = (0,)*len(space[0])
    known = {frozenset({zero})}
    for a in space:
        if not any(a) or next(i for i in a if i) != 1:
            continue
        known |= {frozenset(add(w, a, t) for w in W for t in range(p))
                  for W in known if a not in W}
    return known


def eigenspaces(F):
    return [{v for v in V if act(F, v) == add(o, v, t)} for t in (1, 2)]


def dim(U):
    return {1: 0, p: 1, p*p: 2}[len(U)]


def run():
    sub, alg = subspaces(V), subspaces(E)
    assert len(sub) == 6 and len(alg) == 212
    split = [F for F in E if all(act(F, v) != o for v in V if v != o)
             and any(len(U)>1 for U in eigenspaces(F))]
    closed = tests = jordan = 0
    for A in alg:
        if any(mul(a, b) not in A for a, b in product(A, repeat=2)):
            continue
        closed += 1
        images = {v: {act(a, v) for a in A} for v in V}
        assert (I in A) == all(v in images[v] for v in V)
        assert (I in A) == all(any(dot(z, w) != 0 for z in images[v])
                              for v, w in product(V, repeat=2) if dot(v, w) != 0)
        EC = {C: span(x for v in C for x in images[v]) for C in sub}
        assert max(dim(C)-dim(EC[C]) for C in sub) == max(
            dim(H) for H in sub if len(H & EC[H]) == 1)
        for F in split:
            if not all(mul(a, F) == mul(F, a) for a in A):
                continue
            ev = set.union(*eigenspaces(F))
            assert (I in A) == all(v in images[v] for v in ev)
            tests += 1
            if len(ev) == p:
                jordan += 1
    print("Subspaces:", len(alg), "closed under products:", closed)
    print("Commuting eigenvector tests:", tests, "including nondiagonalizable cases:", jordan)
    assert jordan > 0


    # A mere linear subspace can pass the local test and fail the identity test.
    zero_trace = [A for A in E if (A[0]+A[3]) % p == 0]
    assert I not in zero_trace and all(any(act(A, v) == v for A in zero_trace) for v in V)
    # A unipotent block shows why restricting both slots to eigenvectors fails.
    F = (1, 1, 0, 1)
    line = eigenspaces(F)[0]
    assert len(line) == p
    assert all((v[0]*w[1]-v[1]*w[0]) % p == 0 for v, w in product(line, repeat=2))
    print("Both boundary examples reproduced.")


if __name__ == "__main__":
    run()
