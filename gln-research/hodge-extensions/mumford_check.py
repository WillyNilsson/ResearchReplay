"""Exact finite checks for mumford.tex. Python standard library only."""
from itertools import product, permutations, combinations
from collections import Counter


def character_counts(start):
    return Counter((-b) % 9 for b in range(1,9) for a in range(4)
                   if 3*a <= b - start)


def labels(multiplicities):
    return [(v, n) for v in range(9) for n in range(multiplicities[v])]


def invariant_triples(multiplicities):
    # Exterior power after the cohomological sign or canonical sign.
    return Counter(tuple(j for j, _ in triple)
                   for triple in combinations(labels(multiplicities), 3)
                   if invariant(tuple(j for j, _ in triple)))


def invariant(v):
    return all((a-b) % 3 == 0 for a,b in combinations(v, 2)) and (
        sum(v)-3*v[0]) % 9 == 0


def geometry_checks():
    hol = character_counts(4)
    mer = character_counts(3)
    h1 = hol + Counter({9-j: n for j,n in hol.items()})
    assert sum(hol.values()) == 7 and sum(mer.values()) == 9
    h1t = invariant_triples(h1)
    assert h1t == {(1,4,7): 8, (2,5,8): 8}
    assert not any(invariant((0,0,k)) for k in h1)
    assert not invariant_triples(mer)
    # H^1(K_M) invariant part from two antisymmetrized holomorphic factors.
    assert not any(invariant((0,i,j))
                   for (i,_),(j,_) in combinations(labels(hol),2))
    print("holomorphic", [hol[i] for i in range(1,9)])
    print("adjunction", [mer[i] for i in range(1,9)])
    print("invariant H^3", sorted(h1t.items()), "adjunction H^2,0 = 0")
    # Independent check of the phase group and tensor invariance equations.
    H = {(3*i, 3*j, (-3*i-3*j)%9) for i in range(3) for j in range(3)}
    phases = {tuple((x+s*y)%9 for x,y in zip(g, (-2,1,1))) for g in H for s in range(3)}
    assert len(phases)==27 and all(sum(v)%9==0 for v in phases)
    assert all(v in phases for g in phases for v in permutations(g))
    for triple in product(range(9),repeat=3):
        assert invariant(triple) == all(
            sum(a*b for a,b in zip(triple,v))%9==0 for v in phases)
    print("phase order",len(phases),"full order",6*len(phases),"all 729 triples checked")


# R = Z[q]/(q^6+q^3+1), exact cyclotomic arithmetic.
def reduce_poly(coeff):
    c = list(coeff)+[0]*max(0,6-len(coeff))
    while len(c)>6:
        v = c.pop()
        c[-3] -= v
        c[-6] -= v
    return tuple(c)


def add(*a):
    return tuple(sum(b) for b in zip(*a))


def times(k,a):
    return tuple(k*v for v in a)


def mul(a,b):
    c=[0]*11
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return reduce_poly(c)


zero = reduce_poly([])
one = reduce_poly([1])
q = reduce_poly([0,1])
qi = reduce_poly([0]*8+[1])
x = add(q, qi)


def matmul(a,b):
    return tuple(add(mul(a[2*i],b[j]),mul(a[2*i+1],b[2+j]))
                 for i in range(2) for j in range(2))


def scale(t,a):
    return tuple(mul(t,v) for v in a)


def plus(a,b):
    return tuple(add(x,y) for x,y in zip(a,b))


def determinant(a):
    return add(mul(a[0],a[3]),times(-1,mul(a[1],a[2])))


def arithmetic_checks():
    assert mul(q,qi) == one
    I=(one,zero,zero,one)
    A=(times(-1,q),zero,one,one)
    B=(one,q,zero,times(-1,q))
    a=scale(qi,matmul(A,A))
    b=scale(qi,matmul(B,B))
    for C in (a,b,matmul(a,b)):
        assert determinant(C)==one and add(C[0],C[3]) == x
    x2=mul(x,x)
    x3=mul(x2,x)
    assert add(x3,times(-3,x),one)==zero
    d=add(x2,times(-4,one))
    delta=add(times(3,x2), times(-1,x3),times(-4,one))
    unit=add(x2,times(-1,x),times(-1,one))
    assert delta==times(3,unit) and delta!=zero and d!=zero
    # Compute N_{K/Q}(u) with q -> q^a for a=1,2,4.
    norm=one
    for j in (1,2,4):
        z=add(reduce_poly([0]*j+[1]), reduce_poly([0]*(9-j)+[1]))
        norm=mul(norm,add(mul(z,z),times(-1,z),times(-1,one)))
    assert norm==one
    i,j = [plus(plus(c,c),scale(times(-1,x),I)) for c in (a,b)]
    assert matmul(i,i)==matmul(j,j)==scale(d,I)
    k2 = plus(matmul(i,j),scale(add(x2,times(-2,x)),I))
    assert plus(matmul(i,k2),matmul(k2,i)) == scale(zero,I)
    assert matmul(k2,k2)==scale(times(4,delta),I)
    print("SL2 traces x, quaternion d and Delta, norm = 1 checked in Z[zeta_9]")


if __name__=="__main__":
    geometry_checks()
    arithmetic_checks()

