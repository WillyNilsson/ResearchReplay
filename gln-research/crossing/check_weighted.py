#!/usr/bin/env python3
"""Check the scalar equivalence and the diagonal sign assignment in Adaptive.tex.

Test inputs satisfying the elementary scalar constraints alone need not occur
in any spectral space. They do not establish or disprove the open conjecture.
"""
from itertools import product


def signs():
    n = 0
    for arms in product(range(4), repeat=4):
        pairs = [(arms[i], arms[i+2]) for i in [0, 1] if arms[i] != arms[i+2]]
        possible = any(all(t[a] == -t[b] for a, b in pairs)
                       for t in product((-1, 1), repeat=4))
        assert possible
        n += 1
    print("Arm labelings with feasible signs:", n)


def scalar(D):
    passed = failed = 0
    for p, q in product(range(D+1), repeat=2):
        for m in range(2*D+1):
            for n in range(abs(p-q), m+1):
                if 2*(p*p+q*q) > m*m+n*n or 2*max(p, q) > m+n:
                    continue
                t = max(0, p+q-m)
                if t*t <= 2*(D-p)*(D-q):
                    # Work in doubled units to include half-integral u.
                    u, w = (m-n, 2*n) if m+n <= 2*D else (2*(m-D), 2*(2*D-m))
                    assert min(u, w) >= 0 and u+w <= 2*D
                    assert 2*u+w == 2*m and w <= 2*n
                    assert max(0, 2*p-u)**2 + max(0, 2*q-u)**2 <= w**2
                    passed += 1
                else:
                    # Failing weights. Verify the constant and sqrt coefficients
                    # of the violation R(R-2D+m), with R=sqrt(A^2+B^2).
                    A, B = p-m+D, q-m+D
                    R2 = A*A+B*B
                    assert min(A, B) > 0 and m > D
                    assert R2 > (2*D-m)**2
                    assert A*p+B*q-(A+B)*m+D*(A+B) == R2
                    failed += 1
    assert min(passed, failed) > 0
    print("Accepted scalar inputs and synthetic failing weights:", passed, failed)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are active.")
    signs()
    scalar(10)
