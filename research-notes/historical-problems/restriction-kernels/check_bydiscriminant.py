"""Exact finite checks for bydiscriminant.tex. No cohomology black boxes."""
from math import comb, gcd
from fractions import Fraction as F
from itertools import product


def rank(columns, p):
    pivots = {}
    for c in columns:
        x = [u % p for u in c]
        for j in range(len(x)):
            if not x[j]:
                continue
            if j in pivots:
                x = [(u - x[j] * v) % p for u, v in zip(x, pivots[j])]
            else:
                scale = pow(x[j], -1, p)
                pivots[j] = [(u * scale) % p for u in x]
                break
    return len(pivots)


def local_ranks():
    # Compute the actual Frobenius sum on two copies of the truncated
    # ring without using the Smith calculation of Lemma 2.
    checks = boundary = 0
    for p, powers in [(2, 5), (3, 3), (5, 2), (7, 2)]:
        for i in range(1, powers + 1):
            Q = p ** i
            for k in range(i + 1):
                h = p ** k
                f = Q // h
                for e in [1, 2]:
                    for unit in sorted({1, f - 1}):
                        if gcd(unit, f) != 1:
                            continue
                        # g=[[1,2-e],[0,1]], alpha=(1+t)^(h*unit).
                        # At f=1 take the projection onto coinvariants.
                        a = [sum(comb(j*h*unit % Q, l) for j in range(f)) % p
                             for l in range(Q)]
                        d = [(2-e)*sum(j*comb(j*h*unit % Q, l)
                                      for j in range(f)) % p for l in range(Q)]
                        cols = []
                        for c in range(Q + 1):
                            if c:
                                x = [0]*(Q-c) + a[:c]
                                y = [0]*(Q-c) + d[:c]
                                cols += [[0]*Q if (f == 1 and e == 1) else x + [0]*Q,
                                         x if (f == 1 and e == 1) else y+x]
                            r = rank(cols, p)
                            s = h*(e if f == 1 else 2)
                            if f == 1:
                                assert r == e*c
                            elif e == 2:
                                assert r == 2*max(0, c-Q+h)
                            else:
                                assert r == max(0, c-Q+2*h)
                            if c <= Q-2:
                                assert s-r >= 2
                                if h == 1:
                                    assert r == 0
                                if h > 1 and c <= Q-3:
                                    assert s-r > 2
                            if c == Q-1 and h == 1 and e == 1:
                                assert (s, r) == (2, 1)
                                boundary += 1
                            checks += 1
    print("truncated Frobenius ranks", checks)
    print("length Q-1 counterexamples to the local rank bound", boundary)


def norm_identities():
    checks = failures = 0
    for p, powers in [(2, 7), (3, 4), (5, 3), (7, 2), (11, 1)]:
        for i in range(1, powers + 1):
            P = p**i
            Q = P//2 if p == 2 else P
            h = (p-1)*P
            coeff = [sum(comb(j*P, l) for j in range(p))
                     - p*(l == 0) - (l == h) for l in range(h+1)]
            for b in range(Q+1):
                # Compute N-p-T^h modulo (p^2,pT^b).
                assert all(a % (p*p if j < b else p) == 0
                           for j, a in enumerate(coeff))
                checks += 1
            if p == 2:
                # The same polynomial identity fails at b=Q+1.
                assert coeff[Q] % 4 == 2
                failures += 1
            for b in range(0, max(0, Q-1 if p == 2 else Q-2), 2):
                assert h-b > Q and Q+b < h and b+2 < P
                for length in range(1,Q+b+1):
                    loss = max(0, length-Q)
                    paid = max(0, length-(h-b))
                    assert paid <= loss and (loss == 0 or paid < loss)
    print("norm congruences", checks)
    print("binary failures past the polynomial bound", failures)


def weights():
    for p in (2,3,5,7,11,13,17,19):
        # Directly enumerate SL2 and divide by order.
        counts = [0,0,0]
        for a,b,c,d in product(range(p), repeat=4):
            if (a*d-b*c) % p == 1:
                e = int((a+d-2) % p == 0) + int((a,b,c,d) == (1,0,0,1))
                counts[e] += 1
        assert counts == [p*(p*p-1)-p*p,p*p-1,1]
        for t in range(10):
            assert F(counts[2],sum(counts[1:]))**t == F(1,p**(2*t))
        print("prime", p, "invisible, type one, type two", *counts)
    for n in range(5):
        pairs = [(i,j) for i in range(n) for j in range(i,n)]
        good = 0
        for bits in product(range(2),repeat=len(pairs)):
            a = [[0]*n for _ in range(n)]
            for (i,j), x in zip(pairs,bits):
                a[i][j] = a[j][i] = x
            good += rank(a,2) == n
        probability = F(good,2**len(pairs))
        pred = F(1)
        for i in range(1,n+1,2):
            pred *= 1-F(1,2**i)
        assert pred == probability
        print("symmetric binary test", n, probability)


if __name__ == "__main__":
    local_ranks()
    norm_identities()
    weights()
