"""Finite checks for the odd-operator identity. Python 3, standard library.
The commutator is computed from elementary matrices before collecting words.
No check of closed orbits, invariant theory or cycle classes is made here.
"""
from collections import Counter
from itertools import product


def bracket(z, w, sign):
    # [Eij,Ekl] = Eij Ekl - sign Ekl Eij. Keep coincident diagonal terms.
    i, j = z
    k, l = w
    if j == k:
        yield (i, l), 1
    if i == l:
        yield (k, j), -sign


def normal(word, loc):
    # Members of each odd block anticommute. We never move x across y.
    if len(set(word)) != len(word):
        return (), 0
    ii = [loc[h] for h in word]
    inv = sum(a > b for i, a in enumerate(ii) for b in ii[i+1:])
    return tuple(sorted(ii)), (-1)**inv


def check(p, q):
    X = list(product(range(p), range(p, p+q)))
    Y = [(j, i) for i, j in X]
    h = len(X)
    word = X + Y
    loc = {z: i for i, z in enumerate(word)}
    assert len(loc) == 2*h
    pieces = 0
    # In y Omega, the terminal term vanishes by y^2=0 in the second block.
    for y in Y:
        out = Counter()
        for i, x in enumerate(X):
            for e, hsgn in bracket(y, x, -1):
                # e is even. Move through the rest and use e v = 0.
                for j in range(i+1, 2*h):
                    for z, bsgn in bracket(e, word[j], 1):
                        assert (loc[z] < h) == (j < h)
                        W = word[:i] + word[i+1:j] + [z] + word[j+1:]
                        key, s = normal(W, loc)
                        if s:
                            out[key] += (-1)**i * hsgn * bsgn * s
                            pieces += 1
        assert not any(out.values()), (p, q, y, out)
    # Even Lie algebra invariance by the same direct calculation.
    for block in (range(p), range(p, p+q)):
        for e in product(block, repeat=2):
            out = Counter()
            for j, w in enumerate(word):
                for z, bsgn in bracket(e, w, 1):
                    assert (loc[z] < h) == (j < h)
                    key, s = normal(word[:j]+[z]+word[j+1:], loc)
                    if s:
                        out[key] += bsgn * s
                        pieces += 1
            assert not any(out.values()), (p, q, e, out)
    for x in X:
        assert normal([x]+word, loc)[1] == 0
    return pieces


if __name__ == '__main__':
    cases = list(product(range(5), repeat=2))
    t = sum(check(p, q) for p, q in cases)
    print("Odd top-product identity, dimensions p,q = 0,...,4")
    print("dimension pairs:", len(cases))
    print("tested even and odd generators:", sum((p+q)**2 for p, q in cases))
    print("terms with nonzero coefficient before collecting:", t)
    print("all resulting coefficients vanish")

