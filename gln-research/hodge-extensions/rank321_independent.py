"""Independent check of the actual printed rank321.tex tables and raw Laurent obstructions.

Reads branch data and certificate chains from the manuscript. Full modular rank
is sufficient to certify the ranks of the rational matrices at the sampled
configurations. Uniformity in branch positions uses the geometric flag proof.
"""
from pathlib import Path
from fractions import Fraction
from itertools import permutations, product
from math import comb, gcd, prod
import re
from seven_independent import modular_rank


def parse(path):
    txt = Path(path).read_text()
    table = txt.split(r"s&\text{row}&a&n")[1].split(r"\end{array}")[0]
    rowsets = []
    for line in table.splitlines():
        terms = re.findall(r"\(([-,\d]+)\)",line)
        if terms:
            assert len(terms)==2
            rowsets.append([list(map(int,t.split(","))) for t in terms])
    assert len(rowsets)==8
    cert = txt.split(r"s&v&\epsilon=0&\epsilon=1")[1].split(r"\end{array}")[0]
    rows = []
    for line in cert.splitlines():
        if line.count("&")!=3:
            continue
        _,v,e0,e1 = line.split("&")
        rows.append((int(v),re.findall(r"\d{3}",e0),re.findall(r"\d{3}",e1)))
    assert len(rows)==12
    return rowsets,rows


def data(N,v,an,marks):
    a,n = an
    rs = [v*t%N for t in a]
    assert sum(rs)%N==sum(n)==0 and min(rs)>0
    d = sum(rs)//N-1
    m = d+sum(max(0,t) for t in n)
    q = []
    for p,r,s,t in zip(marks,rs,a,n):
        if not t:
            continue
        e = N//gcd(N,s)
        assert e*r%N==0
        for ell in range(m):
            jet = [0 if i<ell else comb(i,ell)*p**(i-ell) for i in range(m)]
            # Upstairs order of w, order of top form plus 1, Taylor functional.
            q.append((e*t,e*(1+ell+min(t,0))-e*r//N,jet))
    u = sorted(Fraction(l,a) for a,l,_ in q if 0<l<a)+[2]*d
    l = [-1]*d+sorted(Fraction(l,a) for a,l,_ in q if a<l<0)
    assert len(u)==len(l)==m
    return m, q, u, l


def raw_rows(ds):
    ks = list(product(*(range(d[0]) for d in ds)))
    out = []
    for i,j,k in permutations(range(3)):
        for a,l,x in ds[i][1]:
            for b,m,y in ds[j][1]:
                if a<=0 or b>=0:
                    continue
                if (-b*l+a*m)//gcd(a,b)-1>=0:
                    continue
                for d in range(ds[k][0]):
                    out.append([x[u[i]]*y[u[j]] if d==u[k] else 0 for u in ks])
    return out


if __name__=="__main__":
    rowsets,rows = parse(Path(__file__).with_name("rank321.tex"))
    count = 0
    for block,N in enumerate([14,9]):
        for v,c0,c1 in rows[6*block:6*block+6]:
            for ep,chain in enumerate([c0,c1]):
                ds=[data(N,v,rowsets[4*block+i],marks) for i, marks in
                    zip([0,1,2+ep],[(0,1,4,9,16),(2,3,7,11),(-1,2,5)])]
                b = [0,0,0]
                for pos,word in enumerate(chain):
                    j,i,u = map(int,word)
                    j-=1
                    i-=1
                    assert i!=j and b[i]<u
                    assert u==sum(x<=ds[j][3][b[j]] for x in ds[i][2])
                    assert (u==ds[i][0])==(pos==len(chain)-1)
                    b[i]=u
                m=prod(x[0] for x in ds)
                rr=raw_rows(ds)
                rank=modular_rank(rr,101)
                assert rank==m
                print("N=",N,"v=",v,"sign=",ep,"length=",len(chain),
                      "raw equations=",len(rr),"modular rank=",rank,"of",m)
                count+=m
    assert count==1301
    print("Total",count,"coefficients, all 24 printed chains valid.")

