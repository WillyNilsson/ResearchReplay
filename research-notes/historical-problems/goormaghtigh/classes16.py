"""Independent finite calculation for R_5(y)=R_16(x).
Python 3 + NumPy only. Run with assertions enabled.
Every matrix operation uses integers and outputs coordinates modulo 128.
"""
import numpy as np
from functools import lru_cache

q, b, genus = 128,48,21
N=3693600
d1=([-1,-2,-3,-2,-3,-7,-1,-2,-5,1],
    [0,1],[-1,0,-3,1,-3,-5,4,-6,1])
d2=([1,2,1,-1,-2,-1,2,3,1,-1,-1,0,1],
    [0,1],[1,1,-1,-1,-1,1,2,1,-1,0,-1,1])
# Products are bounded well inside the int64 range.
def matmul(a,b):
    k=a.shape[-1]
    assert int(np.max(np.abs(a)))*int(np.max(np.abs(b)))*k<2**51
    return (np.asarray(a,np.int64)@np.asarray(b,np.int64)).astype(np.int64)%q

def pivots(A,n):
    # Choose n independent rows modulo 2. Only rank lower bounds required.
    data=np.packbits(A.astype(np.uint8)&1,axis=1)
    base={};rows=[]
    for j,w in enumerate(data):
        u=int.from_bytes(w,'big')
        while u:
            i=u.bit_length()
            if i not in base:
                rows.append(j);base[i]=u
                if len(rows)==n:return rows
                break
            u^=base[i]
    raise ValueError([n,len(rows)])
def invert(A):
    n=len(A)
    assert A.shape==(n,n)
    # First invert modulo 2, then Newton lift and verify.
    I=np.eye(n,dtype=np.int64)
    w=np.packbits(np.hstack((I,A)).astype(np.uint8)&1,axis=1)
    s=8*w.shape[1]-2*n
    f=[int.from_bytes(t,'big')>>s for t in w]
    for i in range(n):
        pos=n-i-1
        j=next(j for j in range(i,n) if (f[j]>>pos)&1)
        f[i],f[j]=f[j],f[i]
        f=[t^(f[i] if j!=i and ((t>>pos)&1) else 0)for j,t in enumerate(f)]
    k=(n+7)//8
    Z=np.unpackbits(np.frombuffer(b''.join((t>>n).to_bytes(k,'big')for t in f),dtype=np.uint8).reshape(n,k),axis=1)[:,-n:].astype(np.int64)
    for _ in range(3):Z=matmul(Z,2*I-matmul(A,Z))
    assert np.array_equal(matmul(A,Z),I)
    return Z
def ker(A,r):
    # Rows of a kernel basis modulo 128.
    n=A.shape[1]
    S=A[pivots(A,r)]
    cols=pivots(S.T,r)
    holes=sorted(set(range(n)).difference(cols))
    Z=np.eye(n,dtype=np.int64)[holes]
    Z[:,cols]=-matmul(invert(S[:,cols]),S[:,holes]).T%q
    assert not matmul(A,Z.T).any()
    return Z

basis=sorted((4*i+15*j,i,j) for i in range(5*b//4+1) for j in range(4)
             if 4*i+15*j<=5*b)
idx={w:k for k,(w,i,j)in enumerate(basis)}
V=[0]+[k*b-20 for k in range(1,6)]
assert all(idx[k*b]==V[k]-1 for k in range(1,6))
E=np.eye(V[2],dtype=np.int64)
@lru_cache(None)
def yj(j):
    if j<4:return {15*j:1}
    z={}
    for i in range(1,16):
        for u,a in yj(j-4).items():z[u+4*i]=z.get(u+4*i,0)+a
    for i in range(1,4):
        for u,a in yj(j-i).items():z[u]=z.get(u,0)-a
    return z
@lru_cache(None)
def tensor(c):
    T=np.zeros((V[c],V[2],V[c+2]),dtype=np.int64)
    for l,(_,i,j)in enumerate(basis[:V[c]]):
        for r,(_,k,h)in enumerate(basis[:V[2]]):
            for v,w in yj(j+h).items():T[l,r,idx[4*(i+k)+v]]=w
    return T.reshape(V[c],-1)
def matrix(A,c):
    return matmul(A,tensor(c)).reshape((-1,V[2],V[c+2]))

def residue(p,H):
    t=list(p)+[0]*max(0,len(H)-1-len(p))
    while len(t)>=len(H):
        f=t.pop()
        for i,v in enumerate(H[:-1]):t[len(t)-len(H)+1+i]-=v*f
    return t
def divisor(H,X,Y):
    r=len(H)-1; assert H[-1]==1 and b-r in idx
    if r==0:return E[:V[1]]@matrix(E[[idx[b]]],2)[0,:,:V[2]]%q
    def table(p,n):
        z=[[1]+[0]*(r-1)]
        for _ in range(n):
            t=[0]*(r+len(p)-1)
            for i,a in enumerate(z[-1]):
                for j,d in enumerate(p):t[i+j]+=a*d
            z.append(residue(t,H))
        return z
    A=table(X,2*b//4);B=table(Y,4)
    assert list(map(sum,zip(*A[:16])))==list(map(sum,zip(*B[:5])))
    values=[]
    for w,i,j in basis[:idx[b+r]+1]:
        t=[0]*(2*r-1)
        for k,a in enumerate(A[i]):
            for h,d in enumerate(B[j]):t[k+h]+=a*d
        values.append([a%q for a in residue(t,H)])
    J=ker(np.array(values,dtype=np.int64).T,r)
    M=matrix(E[[idx[b-r]]],2)[0,:J.shape[1]]
    assert not M[:,V[2]:].any()
    return matmul(J,M[:,:V[2]])

zero=divisor([1],[],[])
def addflip(A,B):
    # Full products, no random choices.
    P=matmul(B,matrix(A,2)).reshape((-1,V[4]))
    H=ker(P,V[4]-2*b)
    T=ker(H[:,:V[3]],2*b)
    f=T[np.flatnonzero(T[:,-1]&1)[0]]
    R=ker(matrix(f,3)[0],V[2])
    J=matmul(matrix(T,3),R.T).transpose((0,2,1)).reshape(-1,V[2])
    return ker(J,b)
def plus(A,B):return addflip(addflip(A,B),zero)
def minus(A,B):return addflip(addflip(A,zero),B)
def multiple(a,A):
    if a==0:return zero
    if a==1:return A
    R=multiple(a//2,A)
    z=addflip(R,R)
    return addflip(z,zero if a%2==0 else addflip(A,zero))

# Give F_2((s)) series by bits. Only coefficients through s^40 are used.
mask=(1<<41)-1
def mul(u,v):
    t=0
    while u:
        a=u&-u;t^=v<<(a.bit_length()-1);u^=a
    return t&mask
def power(u,k):
    if k==0:return 1
    if k%2:return mul(u,power(u,k-1))
    v=power(u,k//2)
    return mul(v,v)
def inv(u):
    assert u&1
    return power(u,63)
def xor(L):
    z=0
    for a in L:z^=a
    return z&mask
def liftpoly(z):
    return xor((power(z,4*i)<< (60-15*i))for i in range(1,5))^xor((power(z,i)<<(60-4*i))for i in range(1,16))
X=1
for k in range(1,41):X|=liftpoly(X)&(1<<k)
assert not liftpoly(X)
Y=power(X,4)
eta=mul(Y,inv(xor((power(X,i-1)<<(60-4*i))for i in range(1,16,2))))
def series(F,w):
    return xor((power(X,i+4*j)<<int(w-u))for a,(u,i,j)in zip(F,basis)if a%2 and 0<=w-u<=40)
def leading(A):
    wt=[idx[b+u]for u,i,j in basis[:V[1]]]
    f=matmul(invert(A[:,wt]),A)[0]
    h=f.copy();h[:V[1]]=0
    c=min(int(a)&-int(a) for a in h if a)
    assert 4<=c<q and f[wt[0]]==1
    z=mul(mul(eta,series(h//c,b+41)),inv(series(f,b)))
    v=''.join(str((mul(z,power(X,i+4*j))>>u)&1) for u,i,j in basis[:genus])
    return (c.bit_length()-1,v)

def run():
    for (H,X,Y),num,den in [(d1,[0,1,0,0,1,-1],[1,1]),(d2,[-1],[1,1,0,0,-1,1])]:
        test=[0]*(len(den)+len(Y)-1)
        for i,v in enumerate(den):
            for j,u in enumerate(Y):test[i+j]+=v*u
        for i,v in enumerate(num):test[i]-=v
        assert not any(residue(test,H))
    # For Q_5 and Q_3 the square of a primitive 2d-th root gives
    # a primitive d-th root and permutes its conjugates bijectively.
    data=[d1,([0,1],[0],[0]),([0,1],[0],[-1]),
          ([1,1,1,1,1],[0,1],[0]),([1,-1,1,-1,1],[0,0,1],[-1]),
          ([1,1,1],[0,1],[0]),([1,-1,1],[0,0,1],[-1]),d2]
    combos=[[],[],[0,5],[4,2,1],[4,2,0,1],[0,3],[8,3,1,1,1,1],[15,1,1,1,1,0,1]]
    B=[];vals=[]
    for di,cs in zip(data,combos):
        D=multiple(N,divisor(*di))
        for c,A in zip(cs,B):
            if c:D=minus(D,multiple(c,A))
        d,z=leading(D)
        B.append(D); vals.append([int(a)for a in z])
        print(len(B),d,z,flush=True)
    for j in [0,1,2,3,4,5]:
        if j==0:w=[1]+[0]*20
        if j==1:w=[int(i==0)for u,i,a in basis[:21]]
        if j in (2,3):
            y=j-2
            w=[(int(i==0)*int(a%2==0)*(y**a)+int(i==1 and y==0 and a==0)+int(y==0 and i==0 and a==1))%2 for u,i,a in basis[:21]]
        if j==4:w=[0]*20+[1]
        if j==5:w=[0]*19+[1,1]
        pivots(np.array(vals+[w],np.int64),9)
        print('disk',j,''.join(map(str,w)),flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    run()
