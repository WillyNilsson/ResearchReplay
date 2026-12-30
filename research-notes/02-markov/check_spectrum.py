"""Finite checks for the packing and sample-law arguments of spectrum.tex.

Run with ordinary Python 3, with assertions enabled. Only standard modules.
This checks finite identities and combinatorial steps, not the uniform estimates
or the infinite dimensional conclusions.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random


# Root is the empty string. Two states can have the same vertex label.
LABELS = ("", "0", "00", "000", "01", "1", "0")
STATES = range(len(LABELS))
VERTEX = {v: 1 << i for i, v in enumerate(dict.fromkeys(LABELS))}


def child(i, j):
    u, v = LABELS[i], LABELS[j]
    if v.startswith(u) and len(v) > len(u):
        return v[:len(u) + 1]
    return None


# A toy set of allowed children, chosen before seeing any of the lists.
# State 6 has the same label as state 1, but makes a different prediction.
LOW = ({"0", "1"}, {"00", "01"}, {"000"}, set(), set(), set(), {"01"})


def chains(seq, horizon):
    """Vertex masks of all chains grouped by initial observation and length."""
    out = [{1: {VERTEX[LABELS[i]]}} for i in seq]
    for t in reversed(range(len(seq))):
        for u in range(t + 1, min(t + 1 + horizon, len(seq))):
            if child(seq[t], seq[u]) in LOW[seq[t]]:
                for k, masks in out[u].items():
                    out[t].setdefault(k + 1, set()).update(
                        VERTEX[LABELS[seq[t]]] | mask for mask in masks)
    return out


@lru_cache(None)
def packing(masks):
    """Maximum number of pairwise vertex-disjoint witnesses."""
    if not masks:
        return 0
    a, rest = masks[0], masks[1:]
    return max(packing(rest), 1 + packing(tuple(x for x in rest if not a & x)))


def number(witnesses, k):
    return packing(tuple(sorted(set().union(*(w.get(k, ()) for w in witnesses)))))


def check_word(seq, horizon):
    fwd = chains(seq, horizon)
    bwd = chains(seq[::-1], horizon)[::-1]
    top = max(max(row) for row in fwd)
    assert top ** 2 <= 3 * sum(k * k * number(fwd, k) for k in (1, 2, 4))
    bad = set()
    for t, i in enumerate(seq):
        past = {child(i, j) for j in seq[:t]}
        future = {child(i, j) for j in seq[t + 1:t + 1 + horizon]}
        if past & future & LOW[i]:
            bad.add(t)
    count = 0
    for k in range(1, top):
        last_success = {LABELS[i]: t for t, i in enumerate(seq) if k + 1 in fwd[t]}
        assert k * number(fwd, 2 * k) <= len(last_success)
        counted = 0
        for v, t in last_success.items():
            if t not in bad and any(LABELS[seq[u]] == v and k + 1 in bwd[u]
                                    for u in range(t + 1)):
                counted += 1
        assert counted <= number(fwd, k) + number(bwd, k)
        count += counted
    return count


def inverse(matrix):
    n = len(matrix)
    a = [list(map(F, row)) + [F(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        pos = next(i for i in range(j, n) if a[i][j])
        a[j], a[pos] = a[pos], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(n):
            if i != j:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def apply(matrix, vec):
    return [sum(x * y for x, y in zip(row, vec)) for row in matrix]


def pot(p):
    return inverse([[F(i == j) - p[i][j] for j in STATES] for i in STATES])


def return_identity(p, mu):
    """H=1, k=1. Solve separately for the next-visit kernel and for success."""
    R = [[F(0)] * len(p) for _ in p]
    Q = [F(0)] * len(p)
    beta = Q.copy()
    for v in VERTEX:
        members = [i for i in STATES if LABELS[i] == v]
        stop = pot([[F(0) if j in members else p[i][j] for j in STATES]
                    for i in STATES])
        for j in members:
            hit = apply(stop, [row[j] for row in p])
            for i in members:
                R[i][j] = hit[i]
        # Absorb on a successful transition from v. Search arbitrarily
        # far in the future, including after any number of failed visits.
        accept = [[p[i][j] if i in members and child(i, j) in LOW[i] else F(0)
                   for j in STATES] for i in STATES]
        remain = [[p[i][j] - accept[i][j] for j in STATES] for i in STATES]
        future = apply(pot(remain), [sum(row) for row in accept])
        for i in members:
            Q[i] = future[i]
            beta[i] = sum(accept[i][j] * (1 - future[j]) for j in STATES)
    rq = apply(R, Q)
    assert all(0 <= Q[i] <= 1 and Q[i] == rq[i] + beta[i] for i in STATES)
    assert all(mu[i] * R[i][j] == mu[j] * R[j][i] for i in STATES for j in STATES)
    energy = sum(mu[i] * R[i][j] * (Q[i] - Q[j]) ** 2 for i in STATES for j in STATES)
    escape = sum(mu[i] * (1 - sum(R[i])) * Q[i] ** 2 for i in STATES)
    assert sum(mu[i] * beta[i] * Q[i] for i in STATES) == escape + energy / 2


def check_network(rng, trial):
    # A finite connected graph with some zero killing rates.
    n = len(STATES)
    m = [F(rng.randint(1, 7)) for _ in STATES]
    k = [F(1)] + [F(rng.randrange(3)) for _ in range(n - 1)]
    c = [[F(0)] * n for _ in STATES]
    for i in STATES:
        for j in range(i):
            c[i][j] = c[j][i] = F(rng.randrange(4) + (i == j + 1))
    K, alpha = F(2) ** (trial % 7 - 3), F(2) ** (-(trial % 4))
    rate = 1 / (K * alpha)

    def resolvent(extra):
        return inverse([[((sum(c[i]) / m[i] + k[i] + 1 / K + extra)
                          if i == j else -c[i][j] / m[i]) for j in STATES]
                        for i in STATES])

    tilt = apply(resolvent(0), k)
    kernel = resolvent(rate)
    # Integrate the original killed walk under the tilt directly.
    initial = [rate * sum(m[i] * k[i] * kernel[i][j] for i in STATES)
               for j in STATES]
    terminal = apply(kernel, k)
    raw = [[rate * x for x in row] for row in kernel]
    # The transformed walk instead samples after absorbing the tilt.
    U = [[raw[i][j] * tilt[j] / tilt[i] for j in STATES] for i in STATES]
    v = [sum(row) for row in U]
    drop = apply(U, [1 - x for x in v])
    p = [[U[i][j] * v[j] / v[i] for j in STATES] for i in STATES]
    mu = [rate * m[i] * (tilt[i] * v[i]) ** 2 for i in STATES]
    d = [1 - sum(row) for row in p]
    assert all(0 < d[i] < 1 and d[i] == drop[i] / v[i] for i in STATES)
    assert all(mu[i] * p[i][j] == mu[j] * p[j][i] for i in STATES for j in STATES)

    left = [sum(initial[i] * raw[i][j] for i in STATES) for j in STATES]
    right = apply(raw, terminal)
    for length in (1, 2, 3):
        for word in product(STATES, repeat=length):
            i, j = word[0], word[-1]
            direct = left[i] * right[j]
            pred = mu[i] * d[i] * d[j]
            for a, b in zip(word, word[1:]):
                direct *= raw[a][b]
                pred *= p[a][b]
            assert direct == pred
    return_identity(p, mu)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are enabled.")
    rng = Random(20261230)
    total = used = 0
    for length in range(1, 6):
        for word in product(STATES, repeat=length):
            for horizon in (1, 3):
                used += check_word(word, horizon)
                total += 1
    for _ in range(1000):
        seq = tuple(rng.choice(STATES) for _ in range(19))
        used += check_word(seq, rng.randint(1, len(seq)))
        total += 1
    assert used > 0
    print(f"Packing counts passed for {total} list/horizon pairs ({used} counted branches).")
    for trial in range(28):
        check_network(rng, trial)
    print("Sample transforms and return identities passed on 28 networks with exact fractions.")


if __name__ == "__main__":
    main()
