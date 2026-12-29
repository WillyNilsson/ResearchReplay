"""Finite-size checks for sector-J.md, using mpmath only. No proof depends on these tests."""
from mpmath import mp

def evaluate(n, shape):
    mp.dps=3*n+32
    # Maximal angular spread. Shape 2 puts many points near one extreme.
    z=[mp.pi/4*(mp.mpf(i)/(n-1))**shape - mp.pi/8 for i in range(n)]
    Z=[mp.expj(2*t) for t in z]
    A=mp.fsum(mp.expj(t*8/3) for t in z)
    H=mp.matrix(n)
    ell=-n*mp.log(mp.mpf(2)/3)
    for i in range(n):
        for j in range(i):
            t=z[i]-z[j]
            H[i,j]=-mp.j*mp.sin(2*t)/(mp.cos(2*t)+mp.sqrt(mp.mpf(1)/2))
            H[j,i]=-H[i,j]
            ell-=2*mp.log(mp.tan(4*t/3))
    # One LU decomposition for log absolute determinant and bilinear pairing.
    P,L,U=mp.lu(H)
    ell+=mp.fsum(mp.log(abs(U[i,i])) for i in range(n))
    w=mp.ones(n,1)
    for i in range(n):
        w[i]-=mp.fsum(L[i,j]*w[j] for j in range(i))
    for i in range(n-1,-1,-1):
        w[i]=(w[i]-mp.fsum(U[i,j]*w[j] for j in range(i+1,n)))/U[i,i]
    j=mp.fsum(w[i]*Z[i] for i in range(n))
    return ell-mp.log(2*abs(A))*5/24,j/A**mp.mpf('.75')

if __name__=="__main__":
    print('targets 0.26457141365 and 1.02016497864')
    for s in (1,2):
        for m in (8,16,32,64):
            d,j=evaluate(m,s)
            print(s,m,mp.nstr(d,12),mp.nstr(j.real,12),mp.nstr(j.imag,6),flush=True)
