"""Finite exact arithmetic checks for lift.tex and square.tex. Standard library only."""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as Q
from scalar_check import level, p


def coef(n,m,z,i,source,target):
    # Independent primitive tensor calculation by lowest vectors and inversion.
    basis,A,B=level(n,m,i+source)
    if not 0 <= i+source-target < n:
        return Q(0)
    y=basis.index((i+source-target,target))
    x=basis.index((i,source))
    return sum(A[y][k]*B[k][x]*p(n+m-1-2*k,i+source-k,z)
               for k in range(len(basis)))


def W2(n,z,i):
    a=coef(n,2,z,i,0,0)
    d=coef(n,2,z,i,1,1)
    h=a-z*d
    c=coef(n,2,z,i,0,1)
    r=coef(n,2,z,i,1,0)
    if n==1:
        assert (a,d,h,c,r) == (p(2,0,z),p(2,1,z),0,0,0)
        return a,d,h,c,r
    D=(p(n+1,0,z)-z*p(n-1,0,z))/n
    assert a == z**(-i)*(p(n+1,0,z)-i*D)
    assert d == z**(-i-1)*(p(n+1,0,z)-(n-1-i)*D)
    assert h == z**(-i)*(n-1-2*i)*D
    assert c == z**(-i)*i*(n-i)*D
    assert r == (z**(-i-1)*D if i<n-1 else 0)
    return a,d,h,c,r


def prescribe(table, key, value):
    table.setdefault(key,value)
    assert table[key] == value


def check_types(z):
    first,second,third={},{},{}
    for n in range(1,21):
        coeff=[W2(n,z,i) for i in range(n)]
        dual=[W2(n,1/z,i) for i in range(n)]
        for i in range(n):
            a,d,h,c,r=coeff[i]
            aa,dd,hh,cc,rr=dual[i]
            u=(dual[i-1][4]*c if i else 0)
            v=(dual[i+1][3]*r if i<n-1 else 0)
            w=hh*h
            if w:
                D=(v-u)**2/w
                assert (v-u)/D == n-1-2*i
                assert (2*(u+v)+w)/D == n*n-1
            prescribe(first,(u,v,w),1/h if w else Q(0))
            value=first[u,v,w]*h
            if z!=-1:
                q=(a+z*d)/(1+z)
                qq=(aa+dd/z)/(1+1/z)
                assert q==p(n,i,z)
                assert (not w) == (2*i==n-1)
                if not w:
                    assert q==qq!=0
                prescribe(second,(w,q*qq),1/abs(q) if not w else Q(0))
                value+=second[w,q*qq]*q
                assert abs(value)==1
            else:
                q=p(n,i,z)
                a3=coef(n,3,z,i,0,0)
                assert (not w) == (n%2==1)
                if n%2:
                    assert a3/q == Q(n,n+2)-Q(4*i*(n-1-i),n*n-4)
                else:
                    assert not q and not a3
                prescribe(third,(q*q,a3*q),1/q if q else Q(0))
                value+=third[q*q,a3*q]*q
                assert value == 1
    return sum(range(1,21))


def check_centers(z):
    count=0
    for n in range(1,22):
        for j in range(2*n+1):
            for N in range(1,1+n-j//2):
                if j+2*(N-1)>2*n:
                    continue
                count+=1
                c=j+N-1-n
                a=j//2
                P=j%2
                jdual=2*n-(j+2*(N-1))
                u=z**a*p(N,0,z)
                utrans=z**(jdual//2)*p(N,0,z)
                urec=(1/z)**a*p(N,0,1/z)
                assert utrans==z**(n-P)*urec
                assert u/urec==z**(n-P+c)
                # The two strings occur with equal multiplicities by self-duality.
                trace=N*c*(u*u-utrans*utrans)
                assert trace==N*c*u*u*(1-z**(-2*c))
                assert ((-z-1)*trace>0) == (c!=0)
    return count


def check_model(b):
    h0,h1=p(2,0,-b),p(2,1,-b)
    assert -6*(1+b)*(h0+h1)==3*(1+b)*(b-1)**2/b
    assert 12*b*2*h0*h1==-6*(b-1)**2
    assert -12*(1+sum(p(3,i,Q(-1)) for i in range(3)))==-16
    assert -12*(1+sum(p(3,i,Q(-1))**2 for i in range(3)))==-16


if __name__ == '__main__':
    zs=sorted({Q(-a,b) for a in range(1,8) for b in range(1,8)})
    print('Auxiliary interpolation tests:',sum(check_types(z) for z in zs))
    print('Reflected center tests:',sum(check_centers(z) for z in zs if z != -1))
    for z in zs:
        check_model(-z)
    print('Kummer tests on auxiliary diagonal:', len(zs))
