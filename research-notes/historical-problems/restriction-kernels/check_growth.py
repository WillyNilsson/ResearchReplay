"""Finite algebra tests for growth.tex. No number-field existence test."""
from itertools import permutations, product
from math import gcd
from random import Random


def require(b):
    if not b:
        raise AssertionError("finite check failed")


def det(A):
    if not A:
        return 1
    return sum((-1)**i * a * det([row[:i]+row[i+1:] for row in A[1:]])
               for i, a in enumerate(A[0]) if a)


def triangular():
    rng = Random(197921)
    count = 0
    for n, t in product((2, 3, 4, 5, 6, 8, 9, 12, 25, 30), (2, 3, 4, 5)):
        for _ in range(10):
            # Two rows per prime. All unspecified blocks are arbitrary.
            a = [[rng.randrange(n) for _ in range(2*t)] for _ in range(2*t)]
            target = 1
            for i in range(1, t):
                while True:
                    pivot = [[rng.randrange(n) for _ in range(2)] for _ in range(2)]
                    if gcd(det(pivot), n) == 1:
                        break
                for j in range(2):
                    a[2*i+j][:2*i] = [0]*(2*i-2) + pivot[j]
                target *= det(pivot)
            minor = [row[:-2] for row in a[2:]]
            require((det(minor)-target) % n == 0)
            for d in range(2, n+1):
                if n % d == 0:
                    require(gcd(det(minor), d) == 1)
            count += 1
    print("Shifted perfect minors over Z/n and their reductions:", count)


def slopes():
    total = 0
    for p in (2, 3, 5, 7):
        alternating = 0
        for a,b,c,d in product(range(p), repeat=4):
            # J times U = [[c,d],[-a,-b]], including characteristic two.
            alt = (c == b == 0 and (d-a) % p == 0)
            if alt:
                alternating += 1
                bad = [s for s in range(p) if ((a-s)*(d-s)-b*c) % p == 0]
                require(bad == [a])
            total += 1
        require(alternating == p)
    print("Two-dimensional slope matrices:", total)


def compose(a,b):
    return tuple(a[j] for j in b)


def group_checks(n):
    S = list(permutations(range(3)))
    G = list(product(S, range(n)))
    unit = (S[0],0)

    def mul(a,b):
        return compose(a[0],b[0]), (a[1]+b[1]) % n

    def extend(H,g):
        ans = set(H)
        generators = H | {g}
        todo = list(ans)
        while todo:
            x = todo.pop()
            for u in generators:
                y = mul(x,u)
                if y not in ans:
                    ans.add(y)
                    todo.append(y)
        return frozenset(ans)

    subs = {frozenset([unit])}
    todo = list(subs)
    while todo:
        H = todo.pop()
        for g in G:
            if g in H:
                continue
            J = extend(H,g)
            if J not in subs:
                subs.add(J)
                todo.append(J)

    def weights(H):
        return sum(a == S[0] for a,b in H)

    def orbit(H,s):
        return {compose(a,s) for a,b in H}

    def basis(H,s):
        o = orbit(H,s)
        return [weights(H) % n if x in o else 0 for x in S]

    def reps(J,H):
        remain = set(J)
        while remain:
            x = min(remain)
            yield x
            remain -= {mul(x,h) for h in H}

    tests = graphs = wrong_order = 0
    for H in subs:
        if len({a for a,b in H}) * len({b for a,b in H}) > len(H):
            graphs += 1
        for J in subs:
            if not H <= J:
                continue
            h,j = weights(H),weights(J)
            require(j % h == 0)
            for s in S:
                trace = [0] * len(S)
                erroneous = [0] * len(S)
                for a,b in reps(J,H):
                    # Left-translate the whole orbit. Applying a only to s is
                    # invalid when H is not normal in J.
                    shifted = {compose(a,y) for y in orbit(H,s)}
                    trace = [(u+h*(x in shifted))%n for u,x in zip(trace,S)]
                    erroneous = [(u+v)%n for u,v in zip(erroneous,basis(H,compose(a,s)))]
                wrong_order += erroneous != basis(J,s)
                require(trace == basis(J,s))
                parts = {frozenset(orbit(H,y)) for y in orbit(J,s)}
                restriction = [sum((j//h) * basis(H,min(o))[i] for o in parts)%n
                               for i in range(len(S))]
                require(restriction == basis(J,s))
                for u in S:
                    # Pairing with the coset containing u. Normalize values to Z/n.
                    lhs = j * (u in orbit(J,s))
                    rhs = (j//h)*h*sum(u in o for o in parts)
                    require(lhs == rhs)
                tests += 1
    require(wrong_order > 0)
    print("Wrong multiplication order rejected on", wrong_order, "inputs")
    print("S3 x C%d: %d subgroups, %d mixed, %d basis/interval checks"
          % (n, len(subs), graphs, tests))



def matrix_rank(matrix, p):
    a = [list(row) for row in matrix]
    row = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(row,len(a)) if a[i][col]%p), None)
        if pivot is None:
            continue
        a[row],a[pivot] = a[pivot],a[row]
        a[row] = [(x*pow(a[row][col],-1,p))%p for x in a[row]]
        for i in range(row+1,len(a)):
            a[i] = [(x-a[i][col]*y)%p for x,y in zip(a[i],a[row])]
        row += 1
    return row


def augmentation():
    rng = Random(197922)
    tests = 0
    for p,m in ((2,1),(2,2),(2,4),(2,8),(3,3),(3,9),(5,5)):
        for _ in range(120):
            blocks = [[[rng.randrange(p) for _ in range(2)] for _ in range(2)]
                      for _ in range(m)]
            gram = [[blocks[(j//2-i//2)%m][i%2][j%2] for j in range(2*m)]
                    for i in range(2*m)]
            aug = [[sum(block[i][j] for block in blocks)%p for j in range(2)]
                   for i in range(2)]
            require((matrix_rank(gram,p) == 2*m) == (matrix_rank(aug,p) == 2))
            tests += 1
    # In a group of order prime to p, invertible augmentation need not suffice.
    require(matrix_rank([[1,1],[1,1]],3) == 1 and (1+1)%3 != 0)
    print("Cyclic p-group orbit matrices and augmentations:", tests)
    print("Non-p-group counterexample: C2 on two equal rows over F3")


def mixed():
    tests = 0
    for p in (2,3,5):
        for a in range(1,5):
            for counts in product(range(3),repeat=a):
                # counts[b-1] = number of visible primes of ramification p^b
                for j in range(1,a+1):
                    pairs = [(a-b, j-a+b, t) for b,t in enumerate(counts,1) if b > a-j]
                    ordinary = sum(2*t*p**m for m,r,t in pairs)
                    invariants = sum(2*t for m,r,t in pairs)
                    require(invariants <= ordinary <= p**j*invariants)
                    for m,r,t in pairs:
                        require(1 <= r <= j and p**m*p**r == p**j)
                        for x in (0,1,p**r-1):
                            y = (p*x)%(p**(r+1))
                            require((y%p**r) == p*x%p**r)
                            require((y == 0) == (x%p**r == 0))
                    tests += 1
    print("Layer multiplicity profiles:", tests)


if __name__ == "__main__":
    augmentation()
    mixed()
    triangular()
    slopes()
    for n in (2, 3, 4, 6):
        group_checks(n)
