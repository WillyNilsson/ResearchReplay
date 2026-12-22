"""Independent direct adjacency diagonalization, including padded cases."""
from itertools import product
import numpy as np

def multiply(u, s, q, modulus):
    value=0
    while s:
        if s%2: value ^= u
        s >>= 1
        u *= 2
        if u>=q: u ^= modulus
    return value

for b, modulus in [(1,3),(2,7),(3,11)]:
    B=2**b
    for r in range(1,b+1):
        R=2**r
        N=R*B**2
        vertices=list(product(range(R),range(B),range(B)))
        def edge(v,w):
            x,u,t=(a^b for a,b in zip(v,w))
            if not x or not u: return False
            slope=r-x.bit_length()
            return t==multiply(u,slope,B,modulus)
        A=np.array([[edge(v,w) for v in vertices] for w in vertices],dtype=int)
        assert np.all(A==A.T) and np.all(A.sum(1)==(R-1)*(B-1))
        assert not np.any((A@A)*A)
        spectrum=np.linalg.eigvalsh(np.eye(N)-A)
        values=np.rint(spectrum).astype(int)
        assert np.max(abs(values-spectrum)) < 1e-8
        assert np.all(values%R==0)
        expected=R-int(R==B==2)+(B**2-1-r*(B-1))+(B-1)*(2*R-2-int(R==B))
        assert np.count_nonzero(values)==expected
        if r>=2: assert np.all(values!=2)
        for p in (1,1.3,2,20,1000):
            t=1/(p+1)
            assert np.mean(abs(values)**(1-t))<=R**(-t)+B**(-t)*sum(2**(-i*t) for i in range(r))+1e-12
        print(r,b,N,expected,'passed')
