#!/usr/bin/env python3
"""Finite tests of balance.tex. No geometric or infinite-field claim is inferred."""
from itertools import product


def adjoin(V, x):
    return V | frozenset(a ^ x for a in V)


def subs(d):
    # All F_2-linear subspaces of the d-dimensional binary vector space.
    spaces = {frozenset({0})}
    for x in range(1, 1 << d):
        spaces |= {adjoin(V, x) for V in spaces}
    return sorted(spaces, key=lambda V: (len(V), sorted(V)))


def dim(V):
    assert len(V) > 0 and not len(V) & (len(V)-1)
    return len(V).bit_length()-1


def act(A, v):
    return ((A & 3) if v & 1 else 0) ^ ((A >> 2) if v & 2 else 0)


def mul(A, B):
    return act(A, B & 3) | (act(A, B >> 2) << 2)


def transpose(A):
    return (A & 9) | ((A & 2) << 1) | ((A & 4) >> 1)


def perp(V):
    return frozenset(u for u in range(4)
                     if all(bin(u & w).count("1") % 2 == 0 for w in V))


def matrices():
    spaces = subs(2)
    all_spaces = subs(4)
    assert len(spaces) == 5 and len(all_spaces) == 67
    nalgebras = nselfdual = ndefects = 0
    for E in all_spaces:
        if any(mul(A, B) not in E for A in E for B in E):
            continue
        nalgebras += 1
        images = {}
        for C in spaces:
            EC = frozenset({0})
            for A, c in product(E, C):
                EC = adjoin(EC, act(A, c))
            images[C] = EC
        # Raising is identity from lower to upper. E gives all reverse maps.
        # Enumerate stable pairs directly, separately from image dimensions.
        scores = {(D, U): dim(U)-dim(D)
                  for D, U in product(spaces, repeat=2)
                  if D <= U and all(act(A, x) in D for A in E for x in U)}
        m = max(scores.values())
        assert m == max(dim(C)-dim(EC) for C, EC in images.items())
        assert (m == 0) == (9 in E)  # 9 encodes the identity
        assert (m == 0) == any(all(act(A, x) for x in (1, 2, 3)) for A in E)
        ndefects += int(m > 0)
        opt = [pair for pair in scores if scores[pair] == m]
        least = tuple(frozenset.intersection(*Vs) for Vs in zip(*opt))
        most = tuple(frozenset.union(*Vs) for Vs in zip(*opt))
        assert least in opt and most in opt
        if all(transpose(A) in E for A in E):
            nselfdual += 1
            assert most == (perp(least[1]), perp(least[0]))
            assert least[0] <= perp(least[1])
    print("All 67 binary matrix subspaces in size two.")
    print("Multiplicatively closed:", nalgebras, "transpose-stable among them:",
          nselfdual, "defective among all closed:", ndefects)


def matching(sources, targets, E):
    # Structural rank for independent entries on a coordinate pattern.
    used = {}

    def add(i, seen):
        for j, t in enumerate(targets):
            if (sources[i], t) not in E or j in seen:
                continue
            seen.add(j)
            if j not in used or add(used[j], seen):
                used[j] = i
                return True
        return False

    return sum(add(i, set()) for i in range(len(sources)))


def weighted():
    # Coordinate quivers with hard Lefschetz and all coordinate projectors.
    import random
    rng = random.Random(142735)
    total = strict = 0
    for strings in [(3,), (5, 1), (6, 2), (4, 2, 0), (3, 3, 1), (2, 2, 2)]:
        V = [(k, 2*r-h) for k, h in enumerate(strings) for r in range(h+1)]
        dual = lambda v: (v[0], -v[1])
        edges = [(v, (v[0], v[1]+2)) for v in V if v[1] < strings[v[0]]]
        for trial in range(45):
            E = set(edges) | {(v, v) for v in V}
            for _ in range(trial % 12):
                a, b = rng.choices(V, k=2)
                E.update([(a, b), (dual(b), dual(a))])
            for middle in V:
                E |= {(a, b) for a in V for b in V
                      if (a, middle) in E and (middle, b) in E}
            stable = [frozenset(v for v, t in zip(V, bits) if t)
                      for bits in product([0, 1], repeat=len(V))]
            stable = [W for W in stable if all(a not in W or b in W for a, b in E)]
            for run in range(6):
                w = [0]+[rng.randint(0, 3) for _ in range(max(strings))]
                upper = [v for v in V if v[1] > 0 for _ in range(w[v[1]])]
                lower = list(map(dual, upper))
                score = lambda W: sum((v in W)-(dual(v) in W) for v in upper)
                m = max(map(score, stable))
                opt = [W for W in stable if score(W) == m]
                lo, hi = frozenset.intersection(*opt), frozenset.union(*opt)
                assert lo in opt and hi in opt
                assert hi == set(V)-set(map(dual, lo))
                assert (m == 0) == all((v, dual(v)) in E for v in upper)
                for t in (1, 2, 3):
                    assert matching(upper*t, lower*t, E) == t*(len(upper)-m)
                total += 1
                strict += int(m > 0)
    print("Weighted cases:", total, "with positive loss:", strict,
          "each tested at multiplicities 1, 2 and 3.")

def telescoping():
    # Commutator and signed Segre multiplication on every individual string.
    cases = 0
    for h in range(1, 17):
        for i in range((h+1)//2):
            k = h-2*i
            # R is the unit from i+k to i, L^u R L^(k-1-u) from i+1+u to i+u.
            S = {i+1+u: i+u for u in range(k)}
            for a in range(h+1):
                c = int(a in S) - int(a < h and a+1 in S)
                assert c == int(a == i+k) - int(a == i)
                J = lambda x: (-1)**x
                left = J(S[a]) if a in S else 0
                right = J(S[a+1]) if a < h and a+1 in S else 0
                assert left + right == -J(a)*c
            cases += 1
    print("Endpoint commutators and signed divisions:", cases)


if __name__ == "__main__":
    matrices()
    weighted()
    telescoping()
