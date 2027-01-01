"""Exact finite tests for support.tex, independent of check_universal.py.

No imports outside the standard library. The field existence and cohomology
arguments are not computed by these tests.
"""
from itertools import combinations, product
from math import isqrt


def require(test, *witness):
    if not test:
        raise AssertionError(witness)


def full_rank(rows):
    basis = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
        if not value:
            return False
    return True


def slope_tests():
    eye = ((1,),)
    pair = ((0, 1), (1, 1))
    triple = ((0, 1, 0), (1, 0, 1), (0, 1, 1))
    mixed = ((0, 1, 1), (1, 0, 0), (1, 0, 1))
    def option(t, ones, d):
        # Flags are zeros then ones. Start with fixed blocks, add one
        # of two choices and select by the actual trace.
        zeros = t - ones
        if not ones:
            fixed = [eye] * (t - 2)
            variable = ([eye, eye], [pair])
        elif ones == 2:
            fixed = [eye] * (zeros - 1)
            variable = ([eye, pair], [mixed])
        else:
            fixed = [eye] * (zeros - 1)
            variable = ([((0, 1), (1, 0))], [pair])
        rest = []
        if ones > 2:
            length = ones - 1
            if length % 2:
                rest.append(triple)
                length -= 3
            rest.extend([pair] * (length // 2))
        for v in variable:
            rows = []
            for block in fixed + v + rest:
                shift = len(rows)
                for row in block:
                    rows.append(sum(bit << (i + shift) for i, bit in enumerate(row)))
            require(len(rows) == t)
            if sum((row >> i) & 1 for i, row in enumerate(rows)) % 2 == d:
                return rows
        raise AssertionError((t, ones, d))
    tested = 0
    for t in range(2, 66):
        for ones, d in product(range(t), range(2)):
            rows = option(t, ones, d)
            require(full_rank(rows), t, ones, d)
            toggle = [(i >= t-ones) << i for i in range(t)]
            require(full_rank([a ^ b for a, b in zip(rows, toggle)]), t, ones, d)
            require(all(((row >> j) ^ (rows[j] >> i)) & 1 == 0
                        for i, row in enumerate(rows) for j in range(i)), t)
            tested += 1
    print("All binary flag counts, both traces, dimensions 2 through 65:", tested)
    edge_cases = 0
    for t in range(2, 7):
        edges = list(combinations(range(t), 2))
        found = set()
        for bits in product(range(2), repeat=len(edges)):
            vector = 0
            for b, (i, j) in zip(bits, edges):
                vector ^= (b << i) ^ (b << j)
            found.add(vector)
            edge_cases += 1
        require(found == {x for x in range(1 << t) if x.bit_count() % 2 == 0})
    print("Quadratic character edge patterns:", edge_cases)


def group_tests():
    identity = (1, 0, 0, 1)
    def mul(x, y):
        a,b,c,d = x
        e,f,g,h = y
        return ((a*e+b*g) % n, (a*f+b*h) % n,
                (c*e+d*g) % n, (c*f+d*h) % n)
    def inv(x):
        a,b,c,d = x
        require((a*d-b*c) % n == 1)
        return (d, -b % n, -c % n, a)
    def conj(x, y):
        return mul(mul(x,y),inv(x))
    def comm(x, y):
        return mul(conj(x,y),inv(y))
    def generate(gens):
        seen = {identity}
        stack = [identity]
        while stack:
            x = stack.pop()
            for g in gens:
                y = mul(x,g)
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return seen
    def boundary(g):
        a,b,c,d = g
        require(tuple(x % 2 for x in g) == identity)
        require((a-d) % 4 == 0)
        return ((a-1+b+c)//2) % 2
    for k in range(2, 6):
        n = 2**k
        r = (0,n-1,1,n-1)
        u = (1,2,0,1)
        v = (1,0,2,1)
        gen = [u,v,conj((1,0,1,1),u)]
        gamma = generate(gen)
        require(len(gamma)==8**(k-1))
        require(all(boundary(conj(r,x))==boundary(x) for x in gamma))
        require(all(boundary(mul(x,y))==boundary(x)^boundary(y)
                    for x in gamma for y in gen))
        H = generate([comm(r,x) for x in gen] + [comm(u,v)])
        require(H == {x for x in gamma if boundary(x)==0}, k,len(H))
        require(boundary(u)==1 and boundary((n-1,0,0,n-1))==1)
        require(boundary(mul(u,v))==0)
        print("Modulus, principal kernel, commutator subgroup:",n,len(gamma),len(H))
    n=3
    require(comm((0,1,2,0),(1,1,1,2)) == (2,0,0,2))


def arithmetic():
    # Compute halved 2-torsion using the doubling map at EVERY point,
    # independently of the square classes of the three differences.
    counts = {}
    for q in range(5, 8000, 4):
        if q==13 or any(q%i==0 for i in range(2,isqrt(q)+1)):
            continue
        squares = {y*y%q for y in range(q)}
        xroots = {x for x in range(q) if (4*x**3-4*x+5)%q==0}
        if len(xroots)!=3:
            continue
        halved = set()
        for x in range(q):
            denom=(4*x**3-4*x+5)%q
            if denom and denom in squares:
                x2=((3*x*x-1)**2 * pow(denom,-1,q)-2*x)%q
                if x2 in xroots:
                    halved.add(x2)
        isolated = {a for a in xroots if all((a-b)%q in squares for b in xroots)}
        edges = sum((a-b)%q not in squares for a,b in combinations(xroots,2))
        sign = pow(-611,(q-1)//4,q)
        require(isolated==halved and sign==pow(-1,edges,q),q)
        if len(halved)==1:
            require(sign==q-1 and edges==1,q)
        if len(halved)==3:
            require(sign==1 and edges==0,q)
        counts[edges] = counts.get(edges,0)+1
        if q==2753:
            require(len(halved)==1 and sign==q-1)
    require(set(counts)==set(range(4)))
    print("Quartic signs and independent doubling, edge counts 0,1,2,3:",
          [counts[j] for j in range(4)])


if __name__=="__main__":
    slope_tests()
    group_tests()
    arithmetic()
