from math import comb
from fractions import Fraction as F

def check_strings():
    total = 0
    for i in range(1,11):
        for k in range(10):
            n = 2*i+k
            for ell in (n+1,n+3,n+110):
                e = ell+k
                c = comb(e,ell)
                for a in range(i+1):
                    B = [(-1)**(a+r)*comb(a,r)*F(comb(k+a+r,a),comb(e,ell-r)) for r in range(a+1)]
                    for j in range(a+1):
                        assert sum(br*comb(e,ell-j-r) for r,br in enumerate(B)) == (-1)**j
                    scalar = (-1)**a*comb(k+a,a)*F(comb(e+a+1,a),comb(ell,a))
                    assert scalar == c*sum((-1)**r*br for r,br in enumerate(B))
                    total += 1
    print(f"Inverse Lefschetz coefficients and pairing scalars verified on {total} test strings.")
if __name__ == "__main__":
    check_strings()
