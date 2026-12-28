"""Small signed affine planes. Exact character, incidence and norm checks."""
from collections import Counter
for k, poly in enumerate([0b11, 0b111, 0b1011, 0b10011, 0b100101], 1):
    q = 2**k
    field = range(q)
    def mul(a,b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a >= q:
                a ^= poly
        return z
    def chi(a):
        return 1-2*(a & 1)
    assert all({mul(a,b) for b in field} == set(field) for a in range(1,q))
    assert all(sum(chi(mul(u,x)) for x in field) == 0 for u in range(1,q))
    rows = []
    for m in field:
        for b in field:
            row = {(x,mul(m,x)^b): chi(mul(mul(m,m),x)) for x in field}
            assert sum(v*v for v in row.values()) == q
            rows.append(row)
    supports = [set(row) for row in rows]
    assert all(len(s & t) <= 1 for i,s in enumerate(supports) for t in supports[:i])
    for u in field:
        freq = [mul(m,m)^mul(u,m) for m in field]
        assert max(Counter(freq).values()) <= 2
        for index,row in enumerate(rows):
            m,b = divmod(index,q)
            assert all(sign*chi(mul(u,y)) == chi(mul(u,b))*chi(mul(freq[m],x))
                       for (x,y),sign in row.items())
    print('Signed incidence and Fourier identities passed over field of order',q)
