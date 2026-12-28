"""Finite consistency tests only, using the Python standard library."""
from fractions import Fraction as F
from itertools import product
from math import prod

def test_sign_matrices():
    H=[[1]]
    for j in range(7):
        n=2**j
        for i,k in product(range(n),repeat=2):
            assert sum(a*b for a,b in zip(H[i],H[k]))==n*(i==k)
        assert all(sum(abs(x) for x in row)==n for row in H)
        H=[row+row for row in H]+[row+[-x for x in row] for row in H]
    print('Sylvester witnesses checked through dimension 64')

def weights(r):
    # Lagrange evaluation at 0 at the nodes 1/j.
    nodes=[F(1,j) for j in range(1,r+1)]
    c=[prod(y/(y-x) for y in nodes if y!=x) for x in nodes]
    for k in range(r):
        assert sum(b*x**k for b,x in zip(c,nodes))==int(k==0)
    return list(zip(c,nodes))

def test_masks():
    # Two groups. In each group the size bit specifies a biased
    # law on two latent site bits. The second site's activation depends
    # on the size. Site zero of group zero is conditioned to be copied.
    bits=(0,1)
    states=list(product(bits, repeat=3))
    def prob(b,s):
        return F(s+1 if b else 2-s,3)
    def refresh(b,a,s,t):
        return t*(b==a)+(1-t)*prob(b,s)
    def one(first,second,t):
        s,a,b=first
        r,c,d=second
        return (1-t)*F(1,2)*prob(c,r)*prob(d,r)+t*(r==s)*refresh(c,a,r,t)*refresh(d,b,r,t)
    # The target copying indicators each have probability t.
    # After division by t^2 the remaining noise has degree 1+3=4.
    def kernel(u,v,t):
        s,a,b=u[0]
        r,c,d=v[0]
        return (s==r)*(a==c)*refresh(d,b,r,t)*one(u[1],v[1],t)
    space=list(product(states,repeat=2))
    t=F(1,2)
    coeff=weights(5)
    nonzero=0
    for u in space:
        # independent conditional expectation given s,a, with an
        # input mask coupling both groups, and a separate output mask
        s,a,b=u[0]
        total=F()
        for v in space:
            r,c,d=v[0]
            l,h,k=v[1]
            ideal=(r==s)*(a==c)*prob(d,r)*F(1,2)*prob(h,l)*prob(k,l)
            if r==s and a==c:
                extrapolated=sum(w*kernel(u,v,t*x) for w,x in coeff)
                assert ideal==extrapolated
                nonzero+=1
                assert (u[1][0]*d*l)*extrapolated==(u[1][0]*d*l)*ideal
            else:
                assert ideal==kernel(u,v,t)==0
            total+=ideal
        assert total==1
    print('Conditional kernel checked on',len(space)**2,'entries including',nonzero,'positive entries')

def test_offset():
    for n in range(1,101):
        for slot in range(n-1,2*n-1):
            ranks=[slot-o for o in range(2*n-1) if 0<=slot-o<n]
            assert sorted(ranks)==list(range(n))
            assert F(len(ranks),2*n-1)**2>=F(1,4)
    print('Offset multiplicities and quarter bound checked for sizes 1 through 100')

if __name__=='__main__':
    test_sign_matrices()
    test_masks()
    test_offset()
