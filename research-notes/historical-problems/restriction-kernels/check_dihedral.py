"""Small finite tests for dihedral.tex.

Run with python3 -I check_dihedral.py. Only the standard library is used.
The tests verify finite algebra and leave the arithmetic existence
arguments to the manuscript and its companion incidence estimate.
"""

from itertools import permutations, product


def check(value, context):
    if not value:
        raise AssertionError(context)


def compose(g, h):
    return tuple(g[i] for i in h)


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def closure(gens):
    one = tuple(range(len(next(iter(gens)))))
    seen = {one}
    todo = [one]
    while todo:
        g = todo.pop()
        for h in gens:
            x = compose(g, h)
            if x not in seen:
                todo.append(x)
                seen.add(x)
    return frozenset(seen)


def subgroups(group):
    one = tuple(range(len(next(iter(group)))))
    trivial = frozenset({one})
    seen = {trivial}
    todo = [trivial]
    while todo:
        h = todo.pop()
        for g in group - h:
            a = closure(h | {g})
            if a not in seen:
                todo.append(a)
                seen.add(a)
    return sorted(seen, key=lambda a: (len(a), sorted(a)))


S3 = tuple((0,) + p for p in permutations((1, 2, 3)))
M = range(4)


def check_module():
    # The binary plane is represented by integers 0,...,3 with XOR sum.
    for g in S3:
        for i, j in product(M, repeat=2):
            check(g[i ^ j] == g[i] ^ g[j], "linearity")
    commutant = []
    for a, b in product(M, repeat=2):
        f = (0, a, b, a ^ b)
        if all(compose(f, g) == compose(g, f) for g in S3):
            commutant.append(f)
    check(commutant == [(0, 0, 0, 0), (0, 1, 2, 3)], "endomorphisms")

    cocycles = set()
    for vals in product(M, repeat=5):
        d = (0,) + vals
        if all(d[S3.index(compose(g, h))] == d[i] ^ g[d[j]]
               for i, g in enumerate(S3) for j, h in enumerate(S3)):
            cocycles.add(d)
    check(cocycles == {tuple(g[m] ^ m for g in S3) for m in M}, "H^1(S3,M)")
    for ell in (1, 2, 3):
        hist = [0] * 4
        for bits in product(range(2), repeat=6):
            row = []
            for x in M:
                val = sum(bit * (g[x] & ell).bit_count()
                          for g, bit in zip(S3, bits)) % 2
                row.append(val)
            check(row[0] == 0 and row[3] == row[1] ^ row[2], "row linearity")
            hist[row[1] + 2 * row[2]] += 1
        check(hist == [16] * 4, "six-symbol Legendre pattern")
    print("S3: 2 equivariant endomorphisms, 4 cocycles, H^1 = 0")
    print("Legendre rows: each of the 4 functionals occurs 16 times for each ell")


def all_signed():
    # 4*i + 2*j + sign, with i the root and j its fibre number.
    rows = []
    for e, a0, a1, *flips in product(range(2), repeat=7):
        a = (a0, a1)
        rows.append(tuple(4 * (i ^ e) + 2 * (j ^ a[i])
                          + (s ^ flips[2 * i + j])
                          for i, j, s in product(range(2), repeat=3)))
    return tuple(rows)


def root(g, i):
    return g[4*i] // 4


def abelian(g):
    d = tuple((g[4*i] ^ g[4*i+2]) & 1 for i in range(2))
    a = tuple((g[4*i] >> 1) & 1 for i in range(2))
    return d + a


def check_group(group):
    check(len(set(group)) == 128, "signed permutation degree")
    check(all(compose(g, h) in group for g, h in product(group, repeat=2)),
          "group law")
    kernel = {g for g in group if root(g, 0) == 0}
    gen = [g for g in kernel if sum(abelian(g)) == 1]
    central = {g for g in kernel if not any(abelian(g))}
    check(len(central) == 4, "central subgroup")
    check(closure({compose(g, g) for g in kernel}) == central, "Frattini subgroup")
    choices = [[g for g in gen if abelian(g)[r]] for r in range(4)]
    for gs in product(*choices):
        check(closure(gs) == kernel, "singleton generation")
    flag = [kernel]
    for layer in (lambda g: abelian(g)[:2], lambda g: abelian(g)[2:],
                  lambda g: (g[0] & 1, g[4] & 1)):
        for allowed in ({(0, 0), (1, 1)}, {(0, 0)}):
            part = {g for g in flag[-1] if layer(g) in allowed}
            check(len(part) * 2 == len(flag[-1]), "flag index")
            check(all(compose(compose(g, h), inverse(g)) in part
                      for g in group for h in part), "normality")
            flag.append(part)
    print("Signed group: 128 elements, 6 normal quadratic stages,",
          len(choices[0])**4, "generating choices")


# Free coordinates (X_{00},R_0,X_{10},R_1) followed by M.
# The other two X's satisfy X_{i,1} = 2 R_i - X_{i,0}.
def add(x, y, e=1):
    return (x[0]+e*y[0], x[1]+e*y[1], x[2]+e*y[2], x[3]+e*y[3],
            x[4] ^ (y[4] if e % 2 else 0))


def translate(x, m):
    return x[:4] + (x[4] ^ m,)


base = tuple(tuple(int(j == i) for j in range(5)) for i in range(4))
points = (base[0], (-1, 2, 0, 0, 0), base[2], (0, 0, -1, 2, 0))
zero = (0, 0, 0, 0, 0)


def action_on_basis(g, m, v):
    images = []
    for i in range(2):
        r = base[2 * root(g, i) + 1]
        xs = []
        for j in range(2):
            k = g[4*i + 2*j]
            x = points[k // 2]
            if k % 2:
                r = add(r, x, -1)
                x = add(zero, x, -1)
            xs.append(translate(x, m[i]))
        r = translate(r, v[i])
        check(add(xs[0], xs[1]) == add(r, r), "action respects halves")
        images.extend((xs[0], r))
    return images


def act(images, sigma, x):
    y = translate(zero, sigma[x[4]])
    for e, v in zip(x, images):
        if e:
            y = add(y, v, e)
    return y


def check_cochain(group):
    # Cover all pairs of signed permutations. Additional data on the
    # free module are deterministic samples, without Galois assumptions.
    samples = []
    for n, g in enumerate(group):
        sigma = S3[n % 6]
        m = ((n ^ (n >> 5)) % 4, ((n >> 2) ^ (n >> 4)) % 4)
        v = (((n >> 3) ^ n) % 4, ((n >> 1) ^ (n >> 5)) % 4)
        samples.append((g, sigma, m, v, action_on_basis(g, m, v)))
    nonzero = dependent = 0
    for (g, sigma, m, v, images), (h, _, n, u, second) in product(samples, repeat=2):
        r, s = root(h, 0), root(h, 1)
        d, e = abelian(h)[:2]
        differential = (m[r] if d else 0, m[s] if e else 0)
        nonzero += differential[0] != differential[1]
        if d == e == 1 and m[0] == m[1] != 0:
            check(differential[0] == differential[1], "repeated-label relation")
            dependent += 1
        mc = (m[r] ^ sigma[n[0]], m[s] ^ sigma[n[1]])
        vc = (v[r] ^ sigma[u[0]] ^ differential[0],
              v[s] ^ sigma[u[1]] ^ differential[1])
        direct = [act(images, sigma, x) for x in second]
        check(direct == action_on_basis(compose(g, h), mc, vc), "cochain identity")
    check(nonzero > 0 and dependent > 0, "nontrivial cochain samples")
    print("Cochain identity:", len(samples)**2, "pairs with",
          nonzero, "nonzero sums and", dependent, "nontrivial cancellations")



def conjugate(h, g):
    return frozenset(compose(compose(g, j), inverse(g)) for j in h)


def weights(group, sub, reps):
    # For P x P over L x 1 the two coordinates are a left coset and
    # a group element. The extra marks are fixed in the complement.
    out = {}
    for l in reps:
        cosets = {frozenset(compose(g, j) for j in l) for g in group}
        for h in sub:
            actual = set()
            free = set()
            for coset, p in product(cosets, group):
                orbit1 = {(frozenset(compose(g, j) for j in coset), p) for g in h}
                orbit2 = {(frozenset(compose(g, j) for j in coset), compose(g, p))
                          for g in h}
                actual.add(len(orbit1))
                free.add(len(orbit2))
            expected = {len(h) // len(h & conjugate(l, g)) for g in group}
            check(actual == expected and free == {len(h)}, "orbit sizes")
            out[h, l] = min(actual)
    return out


def check_profiles(group, name):
    sub = subgroups(group)
    cclass = {h: {conjugate(h, g) for g in group} for h in sub}
    reps = [h for i, h in enumerate(sub) if not cclass[h].intersection(sub[:i])]
    wt = weights(group, sub, reps)
    # Exhaustive profiles in Z/4, also with projection to Z/2.
    choices = (frozenset({0}), frozenset({0, 2}), frozenset(range(4)))
    flags = [(h, j, len(h) // len(j)) for h in sub for j in sub if j < h]
    count = 0
    for vals in product(choices, repeat=len(reps)-1):
        a = {x: value for h, value in zip(reps, vals + (choices[0],))
             for x in cclass[h]}
        if any(not a[h] <= a[j] or any((e*y) % 4 not in a[h] for y in a[j])
               for h, j, e in flags):
            continue
        count += 1
        for h in sub:
            b = {0}
            for l, y in product(reps, a[sub[0]] - {0}):
                m = wt[h, l] if y in a[l] else len(h)
                b = {(x + j*m*y) % 4 for x in b for j in range(4)}
            check(b == a[h], "profile on the actual group")
            check({x % 2 for x in b} == {x % 2 for x in a[h]}, "projected profile")
    check(count > 1, "profile coverage")
    print(name + ":", len(sub), "subgroups,", len(reps), "conjugacy classes,",
          count, "compatible Z/4 profiles")


def main():
    check_module()
    signed = all_signed()
    check_group(signed)
    check_cochain(signed)
    r = (1, 2, 3, 0)
    s = (0, 3, 2, 1)
    check_profiles(closure({r}), "C4")
    check_profiles(closure({compose(r, r), s}), "C2 x C2")
    check_profiles(closure({r, s}), "D8")
    print("All finite tests passed.")


if __name__ == "__main__":
    main()

