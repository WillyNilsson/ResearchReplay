#!/usr/bin/env python3
"""Small, deterministic algebra checks for the working draft. Python 3, no dependencies.

No curves are sampled. The second C8 in the coefficient group models the
8-torsion of a divisible summand. The first is a cyclic subgroup of a
finite paired quotient. Projection forgets the second coordinate.
"""
from itertools import product, permutations

def rotate(word, n, k=1):
    return ((word << k) | (word >> (n-k))) & ((1 << n)-1)

def flag(n):
    """Ideals (1+z)^(n-j) in the cyclic binary module of dimension n."""
    assert n in (1, 2, 4, 8)
    spaces = [set(range(1 << n))]
    for _ in range(n):
        spaces.append({x ^ rotate(x, n) for x in spaces[-1]})
    spaces.reverse()
    out = []
    for j in range(1, n+1):
        B, Bp = spaces[j], spaces[j-1]
        assert len(B) == (1 << j) and Bp < B
        assert {rotate(w, n) for w in B} == B
        assert (1 << n)-1 in B
        d = min(bin(w).count("1") for w in B-Bp)
        words = [w for w in B-Bp if bin(w).count("1") == d]
        for z in words:
            assert {w for w in B if not (w & ~z)} == {0,z}
            common = (1 << n)-1
            for k in range(n):
                common &= rotate(z, n, k)
            assert common == ((1 << n)-1 if j == 1 else 0)
        out.append(d)
    return list(reversed(out))

def add(x, y):
    return tuple((u+v) % 8 for u,v in zip(x,y))

def mul(r, x):
    return tuple((r*u) % 8 for u in x)

def plus(A, B):
    return frozenset(add(a,b) for a in A for b in B)

def cyclic(x):
    return frozenset(mul(t,x) for t in range(8))

def subgroups():
    # Enumerate independently by adjoining one element at a time.
    all_points = set(product(range(8),repeat=2))
    zero = frozenset({(0,0)})
    seen, todo = {zero}, [zero]
    while todo:
        H = todo.pop()
        for x in all_points-H:
            K = plus(H,cyclic(x))
            if K not in seen:
                seen.add(K)
                todo.append(K)
    return sorted(seen, key=lambda x:(len(x),sorted(x)))

def q(A):
    return frozenset((x[0],) for x in A)

def verify_diagrams():
    # Coordinates are indexed by the order of the subgroup of G.
    S = subgroups()
    Z = S[0]
    assert len(S)==37
    admissible = [dict([(8,Z)])]
    for j in [4,2,1]:
        admissible = [{**D, j:B} for D in admissible for B in S
                      if D[2*j] <= B and all(mul(2,x) in D[2*j] for x in B)]
    operations = 0
    orders_checked = 0
    for B in admissible:
        A = {j:Z for j in B}
        reduced = {j:q(Z) for j in B}
        # Generate the diagram in the less convenient order, top field first.
        for u in (1,2,4):
            for x in sorted(B[u],reverse=True):
                if x in A[u]:
                    continue
                for d in (4,2,1):
                    y = mul(d,x)
                    if y in A[u]:
                        continue
                    assert mul(2,y) in A[u]
                    operations += 1
                    # Count the actual lengths of all J-orbits on G/U.
                    for j in (1,2,4,8):
                        n = 8//u
                        orbits = {frozenset((i + h*(8//j)) % n for h in range(j))
                                  for i in range(n)}
                        assert sum(map(len,orbits))==n
                        assert {len(o) for o in orbits}=={max(1,j//u)}
                        # Repeated orbits of equal length give the same generator.
                        v = mul(len(next(iter(orbits))), y)
                        assert v in B[j] and mul(2,v) in A[j]
                        A[j] = plus(A[j],cyclic(v))
                        reduced[j] = plus(reduced[j],cyclic((v[0],)))
                        assert reduced[j] == q(A[j])
        assert A == B and all(reduced[j]==q(B[j]) for j in B)
        # In a cyclic subgroup chain all orbit norms have the indicated
        # multiplicity. Recheck section 9.4 for every ordering.
        for order in permutations((1,2,4)):
            actual = {j:Z for j in B}
            total = bound = 0
            for index,u in enumerate(order):
                forced = Z
                for v in order[:index]:
                    forced = plus(forced, frozenset(mul(max(1,u//v),x) for x in B[v]))
                assert forced <= actual[u] <= B[u]
                quotient_order = len(B[u])//len(forced)
                assert quotient_order & (quotient_order-1) == 0
                bound += (8//u)*(quotient_order.bit_length()-1)
                while actual[u] != B[u]:
                    x = min(k for k in B[u]-actual[u] if mul(2,k) in actual[u])
                    total += 8//u
                    for j in B:
                        actual[j] = plus(actual[j],cyclic(mul(max(1,j//u),x)))
            assert actual == B and total <= bound
            orders_checked += 1
    print("C8 x C8 subgroups:",len(S))
    print("All admissible C8 diagrams checked:",len(admissible))
    print("Binary operations checked on actual and projected groups:",operations)
    print("Diagram and order pairs checked for degree bound:",orders_checked)

def product_test():
    # G = C8 x C8 itself. Every mixed subgroup, including non-products.
    S = subgroups()
    def p(H, i):
        return frozenset(x[i] for x in H)
    def B(H):
        return frozenset((a,b) for a,b in product(range(8),repeat=2)
                         if (8//len(p(H,0)))*a%8==0 and (8//len(p(H,1)))*b%8==0)
    entries = {H:B(H) for H in S}
    pairs=0
    for H in S:
        for J in S:
            if J <= H:
                pairs += 1
                assert entries[H] <= entries[J]
                assert all(mul(len(H)//len(J),x) in entries[H] for x in entries[J])
                for i in (0,1):
                    assert (len(H)//len(J)) % (len(p(H,i))//len(p(J,i))) == 0
    for i in (0,1):
        for size in (1,2,4,8):
            full = frozenset(x for x in product(range(8),repeat=2) if size*x[i]%8==0)
            generator = [0,0]
            generator[i]=size%8
            assert entries[full] == cyclic(tuple(generator))
    print("C8 x C8 product diagram, inclusion pairs checked:",pairs)

def matrix_check():
    count = 0
    for a,b,c,d in product([0,1],repeat=4):
        if a==d:
            count += 1
            assert (a*d ^ b*c) ^ ((1^a)*(1^d) ^ b*c) == 1
    print("Trace-zero matrices checked:",count)

if __name__=="__main__":
    for n in (1,2,4,8):
        print(f"C{n} flag minimum weights in descent order:",flag(n))
    verify_diagrams()
    product_test()
    matrix_check()
    print("PASS. These are finite bookkeeping checks, not tests of arithmetic existence.")

