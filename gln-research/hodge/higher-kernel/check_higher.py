"""Exact integer checks for higher.tex. Standard Python 3.9 or later."""
from collections import Counter
from math import gcd, isqrt

counts = Counter()


def check(value):
    if not value:
        raise ArithmeticError("failed check")


def cyclic_data(p, n, m):
    """One tuple for each orbit. Compute valuations in two ways."""
    q = p**n
    check(m >= 3 and (q+1) % m == 0)
    d = gcd(m, 2)
    unused = {j for j in range(1, m) if (d*j) % m}
    qp, qp_inv = p % m, pow(p, -1, m)
    result = []
    for i in range(1, m):
        if i not in unused:
            continue
        O = []
        j = i
        while j in unused:
            unused.remove(j)
            O.append(j)
            j = qp*j % m
        length = len(O)
        check(j == i and length % 2 == 0 and n % length == length//2)

        # Count entries of each cyclic window directly.
        upper = [int(2*x > m) for x in O]
        check(all(2*x != m for x in O))
        r = [sum(upper[(t+u) % length] for u in range(n)) for t in range(length)]
        for t, j in enumerate(O):
            check(O[(t+n) % length] == m-j)
            check(r[t] + r[(t+n) % length] == n)
            check(r[(t+1) % length] == r[t]+1-2*upper[t])

            # Independently multiply the formal weights of the negative
            # character line under n steps of crystalline Frobenius.
            v, z = 0, m-j
            for _ in range(n):
                v += int(2*z < m)
                z = p*z % m
            check(z == j and v == r[t])

            # Verify the pth-power extraction in the Cartier blocks.
            k = j*qp_inv % m
            b, rem1 = divmod(p*k-j, m)
            e, rem2 = divmod(p*((d*k) % m)-(d*j) % m, m)
            check(rem1 == rem2 == 0 and 0 <= b < p and 0 <= e < p)
            check(d*b+(d*j)//m-p*((d*k)//m) == e)
        a, c = min(r), max(r)
        check(c > a and a+c == n)
        result.append((i, length, a, c-a))
    check(not unused and sum(t[1] for t in result) == m-d)
    for mult in (1, 2, 5):
        h_degree_v = 2*mult*sum(L*a for _, L, a, _ in result)
        pol_degree_v = 2*mult*sum(L*b for _, L, _, b in result)
        check(2*h_degree_v+pol_degree_v == 2*mult*(m-d)*n)
        counts["degree comparisons"] += 1
    counts["character lines"] += m-d
    counts["orbits"] += len(result)
    counts["triples"] += 1
    if m == q+1:
        counts["extremal triples"] += 1
        check(result[0] == (1, 2*n, 0, n))
    return result


def main():
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        n = 1
        while p**n <= 20000:
            t = p**n+1
            divs = {m for d in range(1, isqrt(t)+1) if t % d == 0
                    for m in (d, t//d) if m >= 3}
            for m in sorted(divs):
                cyclic_data(p, n, m)
            n += 1
    small = cyclic_data(2, 4, 17)
    large = cyclic_data(233, 19, 229)
    check(small == [(1, 8, 0, 4), (3, 8, 1, 2)])
    check(large == [(i, 38, a, 19-2*a)
                    for i, a in zip((1, 2, 3, 5, 6, 7), (3, 7, 6, 5, 7, 5))])
    for key in sorted(counts):
        print(key, counts[key])
    print("sample rows (representative, length, minimum, amplitude)")
    print(small)
    print(large)


if __name__ == "__main__":
    main()
