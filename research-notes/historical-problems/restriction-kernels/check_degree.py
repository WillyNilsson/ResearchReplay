"""Finite tests for degree.tex. These are not proofs of the global assertions."""
from itertools import product, combinations_with_replacement
from math import isqrt, prod


def require(ok, *witness):
    if not ok:
        raise AssertionError(witness)


def field():
    q,l=257,337
    require(all(p%i for p in (q,l) for i in range(2,isqrt(p)+1)))
    require(l==16**2+9**2 and q%8==l%8==1)
    require(q*l==86609 and q**2*l**3==2527877062897)
    require(2*q*l==173218 and 81*q*q*l==1802939553)
    require(pow(l,(q-1)//2,q)==q-1)
    for p,want in [(13,[3,6,7,10]),(47,[13,18,29,34])]:
        require([x for x in range(p) if (x**4-173218*x*x+1802939553)%p==0]==want)
    for p,want in [(q,240),(l,345)]:
        points=[(x,y) for x,y in product(range(p),repeat=2)
                if (y*y+y-x**3+x-1)%p==0]
        require(len(points)+1==want)
        roots=sorted(x for x,y in points if (2*y+1)%p==0)
        require(roots==([75] if p==q else []))
        print("Prime, points, 2-torsion x-coordinates:",p,want,roots)
    x,y=62,32
    require((y*y+y-x**3+x-1)%q==0)
    slope=(3*x*x-1)*pow(2*y+1,-1,q)%q
    a=(slope*slope-2*x)%q
    b=(slope*(x-a)-y-1)%q
    require((a,b)==(75,128))
    print("Double of (62,32) at 257:",(a,b))
    print("Conductor and discriminant:",q*l,q*q*l**3)


def norm_tests():
    eye=(1,0,0,1)
    nil=(0,0,0,0)
    def mul(g,h):
        a,b,c,d=g
        e,f,r,s=h
        return ((a*e+b*r)%n,(a*f+b*s)%n,(c*e+d*r)%n,(c*f+d*s)%n)
    def act(g,x):
        a,b,c,d=g
        i,j=x
        return ((a*i+b*j)%n,(c*i+d*j)%n)
    def norm(g,d):
        v=eye
        total=nil
        for _ in range(d):
            total=tuple((a+b)%n for a,b in zip(total,v))
            v=mul(g,v)
        return total
    total=0
    for n in (2,4,8):
        X=list(product(range(n),repeat=2))
        for g in product(range(n),repeat=4):
            a,b,c,d=g
            if (a*d-b*c)%n!=1:
                continue
            for order in (2,4,8,16):
                if norm(g,order)!=nil:
                    continue
                total+=1
                fixed={x for x in X if act(g,x)==x}
                T=norm(mul(g,g),order//2)
                Y={act(T,x) for x in X}
                def killed2(group):
                    return sum((2*i)%n==(2*j)%n==0 for i,j in group)
                top={((order//2)*i%n,(order//2)*j%n) for i,j in fixed}
                require(len(top)<=killed2(Y)<=killed2(fixed))
                require(killed2(Y) in [1,4],n,g,order,Y)
                for x,y in X:
                    r,s=act(T,(x,y))
                    require((r*y-s*x)%n==0)
        if n>2:
            # With zero norm omitted this is an odd homocyclic fixed group.
            g=(1,1,0,1)
            require(norm(g,n)==(0,n//2,0,0) and norm(g,2*n)==nil)
            require({x for x in X if act(g,x)==x}=={(i,0) for i in range(n)})
    print("Symplectic actions of zero norm including smaller-order actions:",total)
    print("Transvection countertests when zero norm is omitted: passed")


def later_blocks():
    total=0
    # In the split coordinates U' and D' both send second coordinates
    # into first coordinates and kill the first.  Test every symmetric
    # array, with diagonals prescribed by the inert layer.
    for s in range(1,6):
        pairs=[(i,j) for i in range(s) for j in range(i)]
        for b in (1,2,3):
            D=[(1<<j if b==1 else 0) for j in range(s)]
            for edges in product(range(2),repeat=len(pairs)):
                U=D.copy()
                for (i,j),val in zip(pairs,edges):
                    U[i]^=val<<j
                    U[j]^=val<<i
                for rows in (U,[v^d for v,d in zip(U,D)]):
                    def apply(z):
                        return z^sum((((z>>s)&row).bit_count()%2)<<j
                                     for j,row in enumerate(rows))
                    # The expected inverse of I+U is itself.
                    require(all(apply(apply(1<<i))==(1<<i) for i in range(2*s)))
                    # Wrong slope zero always loses the first coordinate.
                    require((apply(1)^1)==0)
                total+=1
    print("Inert-layer symmetric cross arrays with both shifted tests:",total)


def divisors():
    tested=0
    for d in range(1,8):
        for exps in combinations_with_replacement(range(1,7),d):
            a=max(exps)
            exceptional=(d%2==1 and min(exps)==a)
            for A in range(a,9):
                if A==a and exceptional:
                    # No even rank can sit between t and d.
                    require(exps.count(A)==d and d%2==1)
                    continue
                if a==1 and A>1 and d//2==1:
                    old,new=(),exps
                elif d%2:
                    old,new=exps[1:],exps[:1]
                else:
                    old,new=exps,()
                require(len(old)%2==0 and not(A>1 and old==(1,1)))
                require(not new or (len(set(new))==1 and new[0]<A))
                delay=A-new[0] if new else A
                for j in range(1,A+1):
                    fixed=tuple(min(e,j) for e in old)+(max(0,j-delay),)*len(new)
                    whole=(j,)*len(old)+(max(0,j-delay),)*(2*len(new))
                    require(sum(f>0 for f in fixed)<=sum(f>0 for f in whole))
                    require(prod(2**f for f in whole)==2**(j*len(old)+2*max(0,j-delay)*len(new)))
                    if j==A:
                        require(tuple(sorted(fixed))==exps)
                    if j==1:
                        require(sum(f>0 for f in fixed)%2==0)
                if A==a+int(exceptional):
                    require(len(old)//2+len(new)+1<=(d+1)//2+1+int(exps==(1,1,1)))
                tested+=1
    print("Allowed primary specifications and tower heights:",tested)


if __name__=="__main__":
    field()
    norm_tests()
    later_blocks()
    divisors()
