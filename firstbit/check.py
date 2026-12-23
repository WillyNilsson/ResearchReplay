"""Direct integer Walsh calculation on the product graph, no spectral factorization."""
for r,poly in [(2,7),(3,11),(4,19)]:
    R=1<<r
    def mul(a,b):
        s=0
        while b:
            if b&1:s^=a
            a*=2
            if a>=R:a^=poly
            b//=2
        return s
    def gen(x,a,t,c):
        return bool(x and a and c and t==mul(a,(x&-x).bit_length()-1))
    v=[int(gen(i%R,i//R%R,i//R**2%R,i//R**3)) for i in range(R**4)]
    assert sum(v)==(R-1)**3
    if r<=3:
        support=[i for i,a in enumerate(v) if a]
        assert all(not v[a^b] for a in support for b in support)
    v[0]=1
    h=1
    while h<len(v):
        for j in range(len(v)):
            if j&h:continue
            x,y=v[j],v[j+h]
            v[j],v[j+h]=x+y,x-y
        h*=2
    expected=R**3+(R-1)*(R+R**2-1-r*(R-1)+(R-1)*(2*R-3))
    assert sum(x!=0 for x in v)==expected
    for p in (3,5,7,11):
        assert R**3<=sum(x%p!=0 for x in v)<=expected
    print(R**4,'vertices, real rank',expected,'passed')
    # Direct sum keeps a base edge at equal last coordinate.
    edge=1+R
    assert not gen(1,1,0,0) and gen(1,1,0,1)
    def walsh(v):
        h=1
        while h<len(v):
            for i in range(len(v)):
                if not i&h:v[i],v[i+h]=v[i]+v[i+h],v[i]-v[i+h]
            h*=2
        return v
    base=[int(i==0)-int(gen(i%R,i//R%R,i//R**2,1)) for i in range(R**3)]
    assert base[edge]==-1
    f=walsh(base)
    assert v==[R-(R-1)*x for x in f]+f*(R-1)
    coeff=walsh(v.copy())
    assert coeff[edge]==0
    assert all(x==R**4*int(i==0 or gen(i%R,i//R%R,i//R**2%R,i//R**3)) for i,x in enumerate(coeff))
    for P in [2,2.5,3,6,15]:
        q=1-1/P
        moment=sum(abs(x)**q for x in v)/R**4
        bound=(R-1+(R-1)**q)/R*(1+sum(2**(-i/P) for i in range(r)))*R**(-1/P)+R**(q-1)
        assert moment<=bound+1e-10
    print("v1 same-label failure reproduced, v2 support and moments passed")
