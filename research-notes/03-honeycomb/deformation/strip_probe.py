"""Finite-strip diagnostic for a conjectured amplitude, not a proof of the limit.
Notation uses OpenAI Critical strip-crossing mass on the honeycomb lattice, 2026.
We use its eqs (29) and (35)–(36) to compute m(X). Differentiate after adjoining
a row at spectral parameter zero to get a candidate for the bridge mass.
"""
from mpmath import mp
import sys
def probe(n,prec):
    mp.dps=prec
    lam=mp.pi/8; c=mp.cos(3*lam); C=mp.cos(lam); d=mp.cos(2*lam); eta=2*d-1
    def times(f,g):
        ans=[mp.mpf(0)]*(len(f)+len(g)-1)
        for k,a in enumerate(f):
            for j,b in enumerate(g): ans[k+j]+=a*b
        return ans
    def P(a): return [a*d*d-a**3,(1+2*d)*a*a-d*d,-(1+2*d)*a,1]
    dP=[d*d-3*c*c,(2+4*d)*c,-(1+2*d)]
    f=[-C,1]
    for _ in range(n): f=times(f,P(C))
    def matrix(f,r):
        # Entries [h^i b^3] f(b) b^j, b^4=b^2-h
        M=mp.matrix(r,r+1)
        for j in range(r+1):
            # reduce all odd powers by b^4=b^2-h, formula for b^(2k+3)
            # [b^3] b^(2k+3)=F_{k+1} where F1=F2=1, Fk=F_{k-1}-h F_{k-2}.
            for l in range(max(0,3-j)+(1 if j>3 and j%2==0 else 0),len(f),2):
                k=(l+j-3)//2
                t=1
                for i in range(k//2+1):
                    M[i,j]+=t*f[l]
                    t= -t*(k-2*i)*(k-2*i-1)//((i+1)*(k-i)) if k else 1
        return M
    M=matrix(f,n)
    g=list(mp.lu_solve(M[:,0:n],-M[:,n]))+[1]
    m=n*C-eta*g[-2]
    A=matrix(times(f,P(c)),n+1)
    H=matrix(times(f,dP),n+1)
    G=mp.matrix(times(g,[C,1])) # (b+C)g_X at flat row
    res=mp.norm(A*G)
    gp=mp.lu_solve(A[:,:n+1],-H*G)
    B=2*mp.sin(3*lam)**2*(1-eta*gp[n])
    ratio=2*mp.sin(3*lam)*m/(B*n*mp.sqrt(3)/2)
    return [n,*[mp.nstr(t,17) for t in (m,B,ratio,(ratio-1)*n,res)]]
if __name__=='__main__':
    for n in [int(a) for a in sys.argv[1:]]:
        print(*probe(n,max(65,3*n+32)),flush=True)
