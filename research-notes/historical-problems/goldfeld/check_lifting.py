"""Finite consistency tests only, independent of the analytic proof.

No external packages. Each test uses small finite inputs only.
"""
if not __debug__:
    raise SystemExit("Run without -O so assertions are enabled.")
from itertools import product, permutations

def parity_of_binomial_rows():
    # Test the divided-action quotient at j=5. A basis vector is the
    # polynomial 2^|I| z_I, action multiplication by product (1-2 z_i).
    # D_{j+2} pairing descends modulo 4 and its reduction has zero
    # intersections. Coefficient quotient is the square-zero action.
    j=5
    top=2**j-1
    wt=int.bit_count
    masks=range(top+1)
    def sub(I,z): return (z & I)==I
    def coeff(f):
        ans=list(f)
        for t in (1<<i for i in range(j)):
            for z in masks:
                if z & t: ans[z]-=ans[z^t]
        return ans
    for I in masks:
        vals=[int(sub(I,z))<<wt(I) for z in masks]
        for J in masks:
            vals2=[int(sub(J,z))<<wt(J) for z in masks]
            numerator=sum((-1)**wt(z)*a*b for z,a,b in zip(masks,vals,vals2))
            assert numerator%(1<<j)==0
            assert ((numerator>>j)&1)==int(I|J==top and I&J==0)
            for leading,v in enumerate(coeff([a*(-1)**wt(z&J) for z,a in zip(masks,vals)])):
                assert v%(1<<wt(leading))==0
                expected=(sub(I,leading) and sub(leading^I,J))
                assert ((v>>wt(leading))&1)==expected
    print('D, j=5: 1,024 ordered monomial pairs, 32,768 divided coefficients')

def test_response():
    # One symplectic plane, trivial G0, h in U^2 as four bits.
    # In top degree, applying the leftmost inertia contributes beta.
    def det(x,y): return ((x&1)*((y>>1)&1)) ^ (((x>>1)&1)*(y&1))
    def beta(x,y): return det(x,y>>2)^det(x>>2,y)
    good=0
    table=[[beta(x,y) for y in range(16)] for x in range(16)]
    for x1,x2,x3,x4 in product(range(16),repeat=4):
        goal=table[x1^x2][x3^x4]
        for h in range(16):
            vec=0
            bit=0
            for source, target in ((x1,x3),(x1,x4),(x2,x3),(x2,x4)):
                vec^=source^h
                bit^=table[target][source^h]
            assert vec==0 and bit==goal
            good+=goal
    print('P8: all 1,048,576 choices of five labels,',good,'nonzero responses')

def test_ramified_single():
    # Coordinates a+b pi in O. pi^2=2pi-(m+1).
    # Single component of G. The inverse uniformizer is (2-pi)/(m+1).
    mod=4
    labels=[((a,b),(c,d)) for a,b,c,d in product(range(mod),repeat=4) if (a-c)%2==0]
    assert len(labels)==128
    def det(x,y):
        return x[0]*y[1]-x[1]*y[0]
    def inverse_num(x,m):
        a,b=x
        return (2*a+(m+1)*b,-a)
    count=0
    for m in (1,5,13,17,21,29):
        for x,y in product(labels,repeat=2):
            c=sum(det(a,inverse_num(b,m)) for a,b in zip(x,y))
            d=sum(det(inverse_num(a,m),b) for a,b in zip(x,y))
            assert c%2==d%2==0
            assert c+d == 2*sum(det(a,b) for a,b in zip(x,y))
            assert (c+d)//2%2==(x[0][0]*(y[0][1]+y[1][1])+y[0][0]*(x[0][1]+x[1][1]))%2
            count+=1
    print('R1, R2:',count,'ordered lattice pairs over six coefficients')

def test_square():
    # Corner order (00,10,01,11). a mod 4, b mod 2.
    def ok(a,b):
        if len(set(t%2 for t in a))>1: return False
        if b[0]%2!=b[1]%2 or b[2]%2!=b[3]%2: return False
        return ((a[1]-a[0])//2+b[0]-(a[3]-a[2])//2-b[2])%2==0
    labels=[(a,b) for a in product(range(4),repeat=4) for b in product(range(2),repeat=4) if ok(a,b)]
    assert len(labels)==64
    count=0
    for u in (-3,-1,1,3):
        for a,b in labels:
            assert ok([2*u*v for v in b],a)
            for x,y in product((1,-1),repeat=2):
                signs=(1,x,y,x*y)
                assert ok([v*s for v,s in zip(a,signs)],[v*s for v,s in zip(b,signs)])
        for (a,b),(c,d) in product(labels,repeat=2):
            numerator=sum(x*z-2*u*t*w for x,t,z,w in zip(a,b,c,d))
            determinant=sum(a[j]*d[j]-b[j]*c[j] for j in (0,2))
            assert (numerator+2*u*determinant)%4==0
            assert determinant%2==(a[0]*(d[0]+d[2])+c[0]*(b[0]+b[2]))%2
            count+=1
    print('S1, S2, S3:',count,'ordered lattice pairs and all switch signs')

def test_cubic():
    # F4 = F2[z]/(z²+z+1).
    def mul(x,y):
        xx=x&1
        xz=x>>1
        yy=y&1
        yz=y>>1
        return (xx*yy^xz*yz)+2*(xx*yz^xz*yy^xz*yz)
    def det(x,y): return ((x&1)*(y>>1)) ^ ((x>>1)*(y&1))
    for k,x,y in product(range(4),repeat=3):
        assert det(x,mul(k,y))^det(mul(k,x),y)==(k>>1)*det(x,y)
    print('Cubic: all 64 trace identities')

def test_balanced():
    # Test the noncommuting case on a mixed D and a mixed
    # two-dimensional residue top. pi^2=2, g0=1+pi,
    # D={(x,y): y-pi*x in 2T}. Use coordinates x,z=(y-pi*x)/2.
    # The allowable h=1+2A on T have A preserving D.
    def add(x,y): return tuple(a+b for a,b in zip(x,y))
    def scale(u,x): return tuple(u*a for a in x)
    def mod(x,n): return tuple(a%n for a in x)
    def p(x): return 2*x[1],x[0],2*x[3],x[2]
    def ambient(x): return x[:2]+add(p(x)[0:2],scale(2,x[2:4]))
    def lattice(x):
        a,b,c,d=x
        if (c-2*b)%2 or (d-a)%2: return None
        return a,b,(c-2*b)//2,(d-a)//2
    def top(x): return x[0]%2,x[2]%2
    def halve(x): return tuple(i//2 for i in x)
    allowed=nontrivial=0
    units=[tuple(int(i==j) for i in range(4)) for j in range(4)]
    for a,b,c,d in product(range(4),range(2),range(4),range(4)):
        def A(x):
            r,s,t,u=ambient(x)
            return lattice((a*r+2*b*s,c*r+d*s,a*t+2*b*u,c*t+d*u))
        if any(A(x) is None for x in units): continue
        def g_minus_one(x): return add(p(x),scale(2,add(A(x),p(A(x)))))
        def L(x): return top(add(x,A(p(x))))
        all_L={L(x) for x in units+[tuple(0 for _ in range(4)),(1,0,1,0)]}
        assert len(all_L)==4
        allowed+=1
        assert all(L(x)==top(x) for x in units)
        nontrivial+=any(L(x)!=top(x) for x in units)
        for x in product(range(2),repeat=4):
            y=p(x)
            assert all(t%2==0 for t in g_minus_one(y))
            assert top(halve(g_minus_one(y)))==L(x)
            assert top(add(y,halve(g_minus_one(y))))==L(x)
            assert (mod(g_minus_one(x),2)==(0,0,0,0))==(top(x)==(0,0))
    print('Balanced:',allowed,'admissible operators including',nontrivial,'nonidentity L_g')

if __name__=='__main__':
    parity_of_binomial_rows()
    test_response()
    test_ramified_single()
    test_square()
    test_cubic()
    test_balanced()
