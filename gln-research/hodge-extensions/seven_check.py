"""Independent exact checks for seven.tex. Python standard library only."""
from fractions import Fraction
from itertools import product
from math import gcd

A = [(1,5,11,11),(5,5,8,10),(2,5,10,11)]
N = [(-3,-1,2,2),(-2,-2,1,3),(-3,3,-1,1)]
H = (1,9,11)
J = [v for v in range(14) if gcd(v,14)==1]


def flag_lists(i,u):
    r = [Fraction((u*a)%14,14) for a in A[i]]
    d = sum(r)-1
    assert d.denominator==1 and min(r)>0
    d=int(d)
    top,bot=[],[]
    for b,n in zip(r,N[i]):
        if n>0:
            top.extend([(1-b+k)/n for k in range(n)])
        else:
            bot.extend([(-n-1+b-k)/(-n) for k in range(-n)])
    assert len(top)==len(bot)==4
    return d,sorted(top),sorted(bot)


def flags():
    total=0
    for i in range(3):
        assert sum(A[i])==28 and sum(N[i])==0
        assert [flag_lists(i,v)[0] for v in H]==[1,0,2]
        assert all((n-(4,1,2)[i]*a)%7==0 for n,a in zip(N[i],A[i]))
    for v in J:
        rows=[flag_lists(i,v*h) for i,h in enumerate(H)]
        ds=[d for d,U,L in rows]
        assert sorted(ds)==[0,1,2]
        assert all(rows[i][1]==rows[(i+1)%3][2] for i in range(3))
        upper=[U+[Fraction(2)]*d for d,U,L in rows]
        lower=[[Fraction(-1)]*d+L for d,U,L in rows]
        U84=[[84*t for t in U] for d,U,L in rows]
        assert all(t.denominator==1 for U in U84 for t in U)
        print("v",v,"dimensions",ds,"upper * 84",[[int(t) for t in U] for U in U84])
        forced=[]
        for k in product(*(range(d+4) for d in ds)):
            total+=1
            cyclic=[upper[i][k[i]]>lower[(i+1)%3][k[(i+1)%3]] for i in range(3)]
            assert not all(cyclic)
            if all(k[(i+1)%3]==k[i]+ds[(i+1)%3]-1 for i in range(3)):
                forced.append((k,[i+1 for i in range(3) if not cyclic[i]]))
        assert len(forced)==4
        print("forced cuts and failed strict comparisons",forced)
    assert total==720
    print("checked",total,"position triples, no survivor")


# Exact ring F = Q[q] / (q^6 - q^5 + q^4 - q^3 + q^2 - q + 1).
def poly(c):
    c=list(c)+[0]*max(0,6-len(c))
    while len(c)>6:
        t=c.pop()
        for i in range(1,7):
            c[-i]+=t*(1 if i%2 else -1)
    return tuple(c)


def power(k):
    return poly([0]*(k%14)+[1])


def add(*a):
    return tuple(sum(b) for b in zip(*a))


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def times(*args):
    v=power(0)
    for a in args:
        c=[0]*11
        for i,x in enumerate(v):
            for j,y in enumerate(a):
                c[i+j]+=x*y
        v=poly(c)
    return v


def conjugate(a):
    return add(*(times(poly([x]),power(-i)) for i,x in enumerate(a)))


def matmul(a,b):
    return tuple(add(times(a[2*i],b[j]),times(a[2*i+1],b[2+j]))
                 for i in range(2) for j in range(2))


def matrix_add(a,b):
    return tuple(add(i,j) for i,j in zip(a,b))


def scale(x,A):
    return tuple(times(x,i) for i in A)


def trace(A):
    return add(A[0],A[3])


def symbolic():
    zero,one,two=poly([]),power(0),poly([2])
    identity=(one,zero,zero,one)
    for i,row in enumerate(A):
        for v in J:
            q1,q2,q3,q4=[power(v*a) for a in row]
            ab=times(q1,q2,q2,q3)
            a,b=times(q1,q2),times(q2,q3)
            assert a!=one and b!=one
            T1=(a,zero,minus(one,q1),one)
            T2=(one,times(q2,minus(one,q3)),zero,b)
            tr=trace(matmul(T1,T2))
            assert tr==times(q2,add(one,times(q1,q3)))
            C=times(minus(a,one),minus(b,one))
            T=minus(times(two,tr),times(add(one,a),add(one,b)))
            assert minus(T,C)==times(poly([-2]),minus(one,q2),minus(one,times(q1,q2,q3)))
            assert add(T,C)==times(two,q2,minus(one,q1),minus(one,q3))
            gap=minus(times(T,T),times(C,C))
            Delta=times(*(minus(one,q) for q in (q1,q2,q3,q4)))
            assert Delta==conjugate(Delta) and Delta!=zero
            assert gap==times(two,two,ab,Delta) and gap!=zero
            assert times(C,C)==times(ab,C,conjugate(C))
            # Verify the traceless-matrix calculation without division.
            J1=matrix_add(scale(two,T1),scale(minus(zero,add(one,a)),identity))
            J2=matrix_add(scale(two,T2),scale(minus(zero,add(one,b)),identity))
            K=matrix_add(matmul(J1,J2),scale(minus(zero,T),identity))
            assert matrix_add(matmul(J1,K),matmul(K,J1))==scale(zero,identity)
            assert matmul(K,K)==scale(gap,identity)
        print("row",i+1,"quaternion identity and nonvanishing verified at all primitive roots")


if __name__=="__main__":
    flags()
    symbolic()

