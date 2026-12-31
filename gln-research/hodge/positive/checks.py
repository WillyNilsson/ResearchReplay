"""Finite tests over F_101 for the filtered chain comparisons.

Use R = Q[t] and I = t^d R. The chain basis in polynomial degree N
is the set of weak compositions of N. A full acyclicity rank count
modulo 101 also proves acyclicity over Q for that degree and length.
"""
from functools import lru_cache
from fractions import Fraction

P = 101


def words(n, length):
    if length == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for rest in words(n-i, length-1):
                yield (i,) + rest


@lru_cache(maxsize=60000)
def coinvariant(w):
    # Signed cyclic rotation. Periodicity with odd total sign kills a word.
    choices = [(w[i:]+w[:i], (-1)**(i*(len(w)-1))) for i in range(len(w))]
    word, sign = min(choices)
    return word, 0 if (word, -sign) in choices else sign


def quotient(w, d, a, cyclic):
    weight = sum(j//d for j in w)
    if cyclic:  # F^a C^lambda(R) / F^a C^lambda(I)
        if weight < a or min(w) >= d:
            return w, 0
        return coinvariant(w)
    # P / C(R,I^a) in the first-slot factorization
    return w, int(weight >= a+1 and w[0] < d*a)


def boundary(w, d, a, cyclic):
    col = {}
    if len(w) == 1:
        return col
    for i in range(len(w)):
        u = (w[-1]+w[0],) + w[1:-1] if i == len(w)-1 else (
            w[:i] + (w[i]+w[i+1],) + w[i+2:])
        v, sign = quotient(u, d, a, cyclic)
        if sign:
            col[v] = col.get(v, 0) + (-1)**i * sign
    return {j: x for j, x in col.items() if x}


def rank(cols):
    rows = {}
    for c in cols:
        v = dict(c)
        while v:
            j = min(v)
            if j not in rows:
                inv = pow(v[j], -1, P)
                rows[j] = {l: x*inv % P for l, x in v.items()}
                break
            c = v[j]
            for l, x in rows[j].items():
                y = (v.get(l, 0) - c*x) % P
                if y:
                    v[l] = y
                else:
                    v.pop(l, None)
    return len(rows)


def test(d, a, total, cyclic):
    previous = {}
    kernel = 0
    count = 0
    maximum = a if cyclic else 4
    for degree in range(maximum+1):
        block = {}
        for w in words(total, degree+1):
            v, sign = quotient(w, d, a, cyclic)
            if sign and w == v:
                block[w] = boundary(w, d, a, cyclic)
        for col in block.values():
            composed = {}
            for v, sign in col.items():
                for j, x in previous[v].items():
                    composed[j] = composed.get(j, 0) + x*sign
            assert not any(composed.values())
        r = rank(block.values())
        assert kernel == r, (d, a, total, cyclic, degree-1, kernel-r)
        count += len(block)
        kernel = len(block) - r
        previous = block
    return count


def tree(depth):
    # Finite truncation of sum [V_i^*,D V_i]. Levels 0 through depth.
    diagonal = [Fraction() for _ in range(2**(depth+1)-1)]
    for j in range(1, len(diagonal)):
        w = Fraction(1, 2**((j+1).bit_length()-1))
        diagonal[(j-1)//2] += w
        diagonal[j] -= w
    assert diagonal[0] == 1
    assert sum(diagonal) == 0
    assert all(x == 0 for x in diagonal[1:2**depth-1])
    assert all(x == -Fraction(1, 2**depth) for x in diagonal[2**depth-1:])


if __name__ == "__main__":
    for depth in range(1, 13):
        tree(depth)
    print("Binary shift identity with the finite leaf correction at depths 1 through 12.")
    for cyclic in (False, True):
        total = cases = 0
        for d in (1, 2, 3):
            for a in range(2, 7):
                if d*a > 13:
                    continue
                for n in range(d*a, d*a+4):
                    total += test(d, a, n, cyclic)
                    cases += 1
        print("Cyclic" if cyclic else "Hochschild", "quotient:", cases, "tests,", total, "basis elements.")
