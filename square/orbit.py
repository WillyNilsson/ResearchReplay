"""Direct sparse integer matrix tests. No prices or abstract preflats evaluated."""
from itertools import product
from math import comb

def gate(q,a,b):
    return {(i,l,j,k):v for i,l,j,k in product(range(q),repeat=4)
            if (v:=a*(i==k and j==l)+b*(i==l and j==k))}

def transpose_blocks(A):
    return {(i,k,j,l):v for (i,l,j,k),v in A.items()}

def multiply(A,B):
    rows={}
    for (i,l,j,k),v in B.items():
        rows.setdefault((i,l),[]).append((j,k,v))
    out={}
    for (i,l,j,k),v in A.items():
        for r,s,w in rows.get((j,k),()):
            key=i,l,r,s
            out[key]=out.get(key,0)+v*w
    return {k:v for k,v in out.items() if v}

tests=0
for q in range(2,9):
    for a,b in product([1,-1,2,-2,3,-3],repeat=2):
        if abs(a)>abs(b):
            assert transpose_blocks(gate(q,a,b))==gate(q,b,a)
            a,b=b,a
        if b<0: a,b=-a,-b
        for n in range(16):
            assert a and b>0 and -a<=b
            A=gate(q,a,b)
            adj=transpose_blocks(gate(q,-b,a+q*b))
            scale=a*(a+q*b)
            assert scale!=0
            identity={(i,l,i,l):scale for i,l in product(range(q),repeat=2)}
            assert multiply(A,adj)==identity==multiply(adj,A)
            a,b=-b,a+q*b
            tests+=1
    # Without ensuring the favorable orientation the gate can be singular.
    assert not multiply(gate(q,-q,1),gate(q,0,1))
print(tests,"signed gate steps and 7 singular orientations checked")

def ball(q,n,r):
    return sum(comb(n,k)*(q-1)**k for k in range(r+1))
checks=0
for q in range(2,6):
    for n in range(1,5):
        for r in range(n+1):
            rows=set()
            cols=set()
            for word in product(list(product(range(q),repeat=2)),repeat=n):
                if sum(bool(y and z) for y,z in word)>r: continue
                y,z=zip(*word)
                if 2*sum(map(bool,y))<=n+r: rows.add(y)
                else:
                    assert 2*sum(map(bool,z))<n+r
                    cols.add(z)
            assert len(rows)+len(cols)<=ball(q,n,(n+r)//2)+ball(q,n,(n+r-1)//2)
            checks+=1
assert 3**4-ball(3,4,1)+1==73 and 2*ball(3,4,2)==66
print(checks,"rectangular covers checked")
