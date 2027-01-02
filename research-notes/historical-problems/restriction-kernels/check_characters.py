"""Finite tests for Quadratic characters over a prescribed extension.

Only the Python standard library is needed. No test assumes number-field
realizations or attempts to decide whether a global torsor has a point.
"""
from itertools import product


def span_rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            lead = x.bit_length()
            if lead not in basis:
                basis[lead] = x
                break
            x ^= basis[lead]
    return len(basis)


def subgroup(T, start):
    h = set(start) | {0}
    while True:
        t = h | {T[a][b] for a in h for b in h}
        if t == h:
            return tuple(sorted(h))
        h = t


def all_subgroups(T):
    done = {(0,)}
    queue = list(done)
    while queue:
        h = queue.pop()
        for x in range(len(T)):
            if x not in h:
                k = subgroup(T, h + (x,))
                if k not in done:
                    queue.append(k)
                    done.add(k)
    return sorted(done, key=lambda a: (len(a), a))


def character_vectors(T, h):
    # Quotient by squares, then assign binary coordinates on this quotient.
    zero = subgroup(T, [T[x][x] for x in h])
    e = {x: 0 for x in zero}
    dim = 0
    for x in h:
        if x not in e:
            e.update({T[x][z]: e[z] + (1 << dim) for z in e})
            dim += 1
    assert all(e[T[x][y]] == e[x] ^ e[y] for x in h for y in h)
    return dim, e


def outer(x, y, d):
    return sum(y << (d * j) for j in range(d) if (x >> j) & 1)


def cross(x, y, d):
    return outer(x, y, d) ^ outer(y, x, d)


def abelian(*dims):
    elements = list(product(*(range(n) for n in dims)))
    return [[elements.index(tuple((x + y) % n for x, y, n in zip(a, b, dims)))
             for b in elements] for a in elements]


def dihedral(n, z=1):
    return [[(a % n + (-1) ** (a // n % 2) * (b % n)) % n
             + n * ((a // n ^ b // n) % 2)
             + 2 * n * ((a // (2*n) + b // (2*n)) % z)
             for b in range(2*n*z)] for a in range(2*n*z)]


def group_test(name, T):
    G = tuple(range(len(T)))
    assert all(T[a][T[b][c]] == T[T[a][b]][c] for a, b, c in product(G, repeat=3))
    inv = [T[x].index(0) for x in G]
    groups = all_subgroups(T)
    cv = {h: character_vectors(T, h) for h in groups}
    d0, e0 = cv[G]
    orders = [len(subgroup(T, (g,))) for g in G]
    tuples, cols, ok = {}, {}, {}
    for g in G:
        full_allowed = True
        pack = 0
        for h in groups:
            d, e = cv[h]
            todo = set(G)
            entry = 0
            while todo:
                x = min(todo)
                f, y = 0, x
                while True:
                    todo.difference_update(T[y][z] for z in h)
                    f, y = f + 1, T[g][y]
                    # Return to the original coset iff x^{-1}g^f x is in h.
                    if T[inv[x]][y] in h:
                        break
                v = e[T[inv[x]][y]]
                if f % 2 == 0 and v:
                    full_allowed = False
                entry ^= outer(v, v, d)
                assert e0[T[inv[x]][y]] == e0[g] * (f % 2)
            if orders[g] == 2:
                fixed = 0
                for x in G:
                    if x != min(T[x][z] for z in h):
                        continue
                    a = T[inv[x]][T[g][x]]
                    if a in h:
                        fixed ^= outer(e[a], e[a], d)
                assert entry == fixed
            tuples[g, h] = entry
            pack = (pack << (d*d)) | entry
        cols[g], ok[g] = pack, full_allowed
        assert full_allowed == (orders[g] % 4 != 0)
    for g in G:
        if ok[g]:
            power = 0
            for _ in range(orders[g] if orders[g] % 2 else orders[g] // 2):
                power = T[power][g]
            assert cols[power] == cols[g] and e0[power] == e0[g]
        for x in G:
            assert cols[T[inv[x]][T[g][x]]] == cols[g]
    invs = [x for x in G if orders[x] == 2]
    # The ground diagonal recovers the Artin constraint.
    dim = span_rank(cols[g] for g in invs) - span_rank(e0[g] for g in invs)
    if name == "C4*C2":
        assert dim == 0
    if name.startswith("elementary"):
        assert dim == d0*(d0-1)//2
    if name == "D8*C2":
        s, z, r2 = 4, 8, 2
        h = subgroup(T, (s, r2, z))
        for k, u in ((G, s), (h, r2)):
            d, e = cv[k]
            triple = tuples[s, k] ^ tuples[z, k] ^ tuples[T[s][z], k]
            assert triple == cross(e[u], e[z], d) != 0
    assert span_rank(cross(e0[g], e0[x], d0)
                     for g in G for x in G) == d0*(d0-1)//2
    print(name, "subgroups", len(groups), "unramified table dimension", dim)


def hilbert_odd(a, b, p):
    def valunit(x):
        j = 0
        while x % p == 0:
            x //= p
            j += 1
        return j, int(pow(x, (p-1)//2, p) != 1)
    i, r = valunit(a)
    j, s = valunit(b)
    return (i*j*((p-1)//2) + i*s + j*r) % 2


def local():
    conics = diagonal = 0
    for p in (7, 11, 13, 17, 19, 23, 29, 31):
        squares = {x*x % p for x in range(1, p)}
        for a, b in product(range(1, p), repeat=2):
            assert any((a*x+b) % p in squares for x in squares)
            conics += 1
        for d, u, z in product((1, -1, 2, 3, p, 2*p, -p, p*p), repeat=3):
            # Realize c/d = u(1 - y^2/(du^2)) by taking y = z*u.
            c = u*(d-z*z)
            if c:
                assert hilbert_odd(d, u, p) == hilbert_odd(d, -c, p)
                diagonal += 1
    for m in range(1, 128, 2):
        for x in range(64):
            r = (x*x+8*m)*(2*x*x+16*m+1)
            assert all((y*y-r) % 64 for y in range(64))
    print("Nonzero conic tests", conics, "Hilbert diagonals", diagonal)
    print("Odd m, d=2 nonsolubility modulo 64 on integral x", 64*64)


def models():
    for m in range(1, 2001):
        a, b = -16*m, -16*m-1
        D = m*(16*m+1)
        assert a*b*(a-b)**4 == 16*D
        assert a*a+14*a*b+b*b == 1+256*D
        for x in range(-2, 3):
            X = 4*x+1
            assert X*(X*X+2*(a+b)*X+1) == 64*(x**3-m*(4*x+1)**2)+16*x*x
    print("Kramer-Rohrlich models", 2000)


if __name__ == "__main__":
    for name, T in [("C4*C2", abelian(4, 2)), ("C12", abelian(12)),
                    ("elementary 2^3", abelian(2, 2, 2)),
                    ("elementary 2^4", abelian(2, 2, 2, 2)),
                    ("D8", dihedral(4)), ("D12", dihedral(6)),
                    ("D8*C2", dihedral(4, 2)), ("D16", dihedral(8))]:
        group_test(name, T)
    local()
    models()
