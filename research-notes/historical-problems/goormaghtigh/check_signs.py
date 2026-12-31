"""Independent check of the nodal signs for n=5. Only p=5 at m=20 is omitted.
Usage: python check_signs.py 16 or python check_signs.py for all. Requires check_bounds.py and SymPy.
"""
import sys
import check_bounds as b
from math import gcd,prod
import sympy as sy

# Prime lists from justin, Formula/signs.py. Primality certificates recomputed locally.
primes={
14: [97,282840893,2357031231419,36096816896526247,7701447186222939739357],
16: [31089565477825821739379299760479,11525305337402708832147188346510951271622089],
18: [31,53778154942957,5315989545566333,37358449014790030582009,54738057516647494958935611123554239],
20: [23,29,19242439,61541547163,164563636631861,2220870155893833441177252173],
22: [13,757,21120587,42195719,19533373940617,2602880767989531422633877687445894456706273269716992553987541080873296621471327874361],
}

def main(selected):
    for m,P in primes.items():
        if m not in selected: continue
        D=b.conductor(m,5)[0]
        if m==20:
            assert D%5**57==0
            D//=5**57
        assert D==prod(P) and len(P)==len(set(P)) and gcd(D,20*m*(m-1))==1
        g=(m-2)*3//2; w=(-1)**g
        print("m =",m,"g =",g,"real sign",w)
        for p in P:
            b.certprime(p)
            def root(U,V,z):
                r=sy.gcd(sy.Poly(U,z,modulus=p),sy.Poly(V,z,modulus=p)).monic()
                assert r.degree()==1
                return (-int(r.TC()))%p
            t=root(b.delta[5],b.delta[m],b.T)
            d=1
            for k in (m,5):
                x=root(b.R[k]-t,b.R[k].diff(b.x),b.x)
                d=d*int(b.R[k].diff(b.x,2).subs(b.x,x))%p
            assert d!=0
            split=pow(d,(p-1)//2,p)==1
            print(p,"split" if split else "nonsplit")
            if split:w*=-1
        print("Global sign" if m!=20 else "Product away from 5",w)
        assert w=={14:-1,16:1,18:-1,20:1,22:-1}[m]
if __name__=="__main__":
    assert __debug__
    rows = list(map(int,sys.argv[1:])) or list(primes)
    assert all(n in primes for n in rows)
    main(rows)
