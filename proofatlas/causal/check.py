"""Finite rational checks of the two-atom construction.

No approximation of an infinite probability space by a finite-state model
is used. The identities at selected coordinates use exact geometric tails.
This is not a decision procedure for the infinite trees in the paper.
"""
from fractions import Fraction as F
from itertools import product, combinations

def weight(s):
    return F(3,4)*F(1,2**(sum(s)+3*len(s)))

def measurements(s,on,increment):
    w=weight(s)
    d=1 if on else w
    value=w/8+increment
    plus=w*d/8+w*increment/2
    minus=w*d/8-w*increment/2
    circ=w*(3-2*d)/8
    # Baseline child masses sum to w/32. The changed solution
    # puts half the increment on the next child on its branch.
    child_sum=w/32+increment/2
    assert min(value,plus,minus,circ)>0
    assert value+plus+minus+circ==w/2+increment
    return (value-2*child_sum, circ, plus-w*value/2, minus+w*value/2)

def test_rows():
    count=0
    for length in range(6):
        for s in product(range(4),repeat=length):
            w=weight(s)
            assert sum(weight(s+(i,)) for i in range(7))+w/(4*2**7)==w/4
            for on in (True,False):
                base=measurements(s,on,0)
                for h in (F(1,4),F(1,8)):
                    step=h*F(1,2**(length+1)) if on else F(0)
                    assert base==measurements(s,on,step)
                for z in base:
                    p=w/8
                    xp=[p*(1+eps*z/4) for eps in (-1,1)]
                    assert sum(xp)==2*p and min(xp)>=p/2
                    for c in (F(1,4),F(1,8),F(3,16)):
                        for x in xp:
                            assert 0<c*p/2<x/2
                count+=1
    print('Local measurement identities and positive atom masses:',count)

def test_types():
    c=[(F(1,8),F(1,4)),(F(1,4),F(3,16))]
    targets=[sum(row)/2 for row in c]
    assert targets==[F(3,16),F(7,32)]
    legal=[]
    for a in range(2):
        options=set()
        for b in range(2):
            ratios=tuple(c[b][j]/(2*c[a][j]) for j in range(2))
            assert min(ratios)>0 and max(ratios)<=1
            assert tuple(x*y for x,y in zip(c[a],ratios))==tuple(x/2 for x in c[b])
            options.add(ratios)
        legal.append(options)
    assert legal[0] & legal[1]=={(F(1,2),F(1,2))}
    mean=sum(targets)/2
    assert mean==F(13,64)
    cases=[[],[F(3,16)],[F(7,32)],[F(3,16),F(13,64),F(7,32)]]
    for mask,expected in enumerate(cases):
        chosen=[i for i in range(2) if mask & (1<<i)]
        result=[targets[i] for i in chosen]+([mean] if len(chosen)>1 else [])
        assert sorted(result)==expected
        print('Available types',chosen,'=>',[str(x) for x in expected])
    # The countable extension, tested on a finite sample of indices.
    for a,b in combinations(range(12),2):
        mass=lambda j: F(1,2**(j+1))
        star=lambda i,j: mass(j)/(4 if i==j else 2)
        assert F(1,4)-mass(a)/8<F(1,4)-mass(b)/8
        for j in (a,b):
            possible=lambda i:{star(t,j)/(2*star(i,j)) for t in range(12)}
            assert possible(a) & possible(b)=={F(1,2)}
    print('All finite causal checks passed.')


def test_unequal():
    # Build the two blocks of the stacked matrix directly from q and K.
    qs=((3,11,5,5),(9,1,7,7))
    rows=[]
    for q in qs:
        assert sum(q)==24 and sum(i*v for i,v in enumerate(q))==36
        rows.extend([[i*v for i,v in enumerate(q)],[(3-i)*v for i,v in enumerate(q)]])
    def determinant(M):
        if not M:
            return 1
        return sum((-1)**i*a*determinant([r[:i]+r[i+1:] for r in M[1:]])
                   for i,a in enumerate(M[0]))
    assert determinant(rows)==-15552
    def apply(g):
        return [sum(c*x for c,x in zip(r,g))/F(72) for r in rows]
    J=[1,0,0,1]
    y0,y1=[F(5,24),F(3,24)],[F(7,24),F(9,24)]
    assert apply(J)==y0+y1
    assert apply([1-x for x in J])==y1+y0
    candidate=[F(i,12) for i in [5,7,25,-5]]
    assert apply(candidate)==y1+y1 and min(candidate)<0
    assert apply([1-x for x in candidate])==y0+y0 and max(candidate)>1
    for m in range(1,10):
        p=F(m,20)
        for k in range(101):
            r=F(k,100)
            exists=(2*r!=1 and 0<=(p-r)/(1-2*r)<1)
            assert exists==(r<=p or r>1-p)
    print("Stacked determinant -15552. All four table choices and 909 weight tests passed.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run this replay without Python optimization.")
    test_rows()
    test_unequal()
    test_types()
