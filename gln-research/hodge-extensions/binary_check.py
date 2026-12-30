"""Finite models for binary.tex. Only integer arithmetic and monomial maps."""
from math import gcd

def residue_degrees(k,d):
    return [b for b in range(2*d-3) if (b+2)%d==k]

def orbit(d,k):
    return {k*u%d for u in range(1,d) if gcd(u,d)==1}

def distances(d):
    unseen=set(range(1,d))
    while unseen:
        k=min(unseen)
        coset=orbit(d,k)
        unseen-=coset
        h=max(min(z,d-z) for z in coset)
        yield coset,h

def thresholds(d):
    h=min(h for _,h in distances(d) if h>=2)
    a=d-h-2
    r=h-1
    s=(a+r)//r
    return h,a,r,[a+2-j*r for j in range(s)]

def main():
    pairs=orbits=components=spans=0
    peak=0
    for d in range(3,251):
        for orb,h in distances(d):
            orbits+=1
            assert 6*h>=d
            assert (h==1)==(d in [3,4,6] and orb=={1,d-1})
            if h<2:
                continue
            assert h in orb and d-h in orb
            for b in residue_degrees(h,d):
                c=2*d-4-b
                assert c in residue_degrees(d-h,d)
                small=min(b,c)
                assert small<=d-h-2
                pairs+=1
        if d==3:
            continue
        h,A,r,dirs=thresholds(d)
        assert 0<=A<=d-4 and all(2<=j<=d-2 for j in dirs)
        assert len(dirs)<=9 and (len(dirs)-1)*r<A+1<=len(dirs)*r
        peak=max(peak,len(dirs))
        for b in range(A+1):
            # For fixed direction the surviving images are distinct.
            live=set()
            for u in dirs:
                live.update(range(max(0,b+2-u),min(b,d-2-u)+1))
            assert live==set(range(b+1))
            spans+=1
        if d<=45:
            # At the Fermat point check the rank for each low monomial.
            for b in range(d-3):
                for a in range(b+1):
                    surviving=[j for j in range(2,d-1)
                               if a+j<=d-2 and b-a+d-j<=d-2]
                    assert len(surviving)==d-3-b
                    components+=1
        if all(d%j for j in range(2,int(d**0.5)+1)):
            assert 2*r==d-3 and dirs==[(d+1)//2,2]
    print('Degrees 3 through 250, nonzero character orbits:',orbits)
    print('Complementary degree pairs checked at maximal orbit distance:',pairs)
    print('Fermat multiplication ranks through degree 45:',components)
    print('Sparse joint injectivity checks in all required degrees:',spans)
    print('Largest number of directions in this range:',peak)
    print('Degree 11 (h, A, rank threshold, exponents):', thresholds(11))
    print('These checks test the rank formulas, not rational Hodge classes or cycle existence.')

if __name__=='__main__':
    main()

def fermat_surface(d=11):
    from itertools import product
    units=[u for u in range(1,d) if gcd(u,d)==1]
    hodge=set()
    pairs=set()
    for a in product(range(1,d), repeat=4):
        if sum(a)!=2*d:
            continue
        if all(sum(u*b % d for b in a)==2*d for u in units):
            hodge.add(a)
        if any(a[0]+a[j]==d for j in (1,2,3)):
            pairs.add(a)
    assert hodge==pairs and len(hodge)==270
    print('Fermat surface degree 11, primitive Hodge characters, all paired:',len(hodge))
    print('Predicted primitive dimension after one moving binary block:',len(hodge)*(d-1))

if __name__=='__main__':
    fermat_surface()
