"""Exact voter check of the binary reward decomposition on connected simple graphs."""
from fractions import Fraction as Q
from itertools import permutations, combinations
from math import comb

def solve(rows):
    n=len(rows)
    for i in range(n):
        d=rows[i][i]
        if d<=0:raise AssertionError(d)
        rows[i]=[x/d for x in rows[i]]
        for j in range(n):
            if j!=i and rows[j][i]:
                rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    return [r[n:] for r in rows]

def system(states,terms,boundary):
    ix={s:i for i,s in enumerate(states)}
    rows=[]
    for s in ix:
        reward,jumps=terms(s)
        row=[Q(0) for _ in ix]+reward
        for t,r in jumps:
            if s==t:continue
            row[ix[s]]+=r
            if t in ix: row[ix[t]]-=r
            else:
                for j,q in enumerate(boundary[t]):
                    row[len(ix)+j]+=r*q
        rows.append(row)
    return dict(zip(states,solve(rows)))

def test(n,e):
    v=range(n)
    edges=list(e)+[(y,x) for x,y in e]
    d=[sum(y==x for y,z in edges)for x in v]
    arrows=[(1<<y,1<<x,Q(1,d[x]))for x,y in edges]
    N=(1<<n)-1
    def rep(s):return min(s,N^s)
    def forward(s):
        return [Q(1)],[(rep(s^y),r)for x,y,r in arrows if bool(s&x)!=bool(s&y)]
    vals=system(range(1,1<<(n-1)),forward,{0:[0]})
    B=sum(vals[rep(s)][0]for s in range(N)if s.bit_count()==n//2)/comb(n,n//2)
    def mono(k): return Q(comb(n//2,k)+comb(n-n//2,k),comb(n,k))
    q=1-mono(2)
    def back(s):
        return [Q(1),mono(2)-mono(s.bit_count())],[((s^y)|x,r)for x,y,r in arrows if s&y]
    V={1<<i:[0,0] for i in v}
    for k in range(2,n+1):
        states=[s for s in range(N+1) if s.bit_count()==k]
        V.update(system(states,back,V))
    A,R=V[N]
    if B!=q*A+R:raise AssertionError((e,B,A,R))
    return B,A

def graphs(n):
    v=range(n)
    pairs=list(combinations(v,2))
    m={e:i for i,e in enumerate(pairs)}
    seen=set()
    for mask in range(1<<len(m)):
        if mask in seen or mask.bit_count()<n-1:continue
        e=[p for p,i in m.items() if mask>>i&1]
        for perm in permutations(v):
            seen.add(sum(1<<m[tuple(sorted((perm[i],perm[j])))]for i,j in e))
        reached={0}
        for _ in v:
            for i,j in e:
                if i in reached or j in reached: reached.update((i,j))
        if len(reached)==n: yield e

def barbell(a,b,L):
    # The left distinguished vertex is 0 and the right one is a.
    seq=[0]+list(range(a+b,a+b+L-1))+[a]
    return (list(combinations(range(a),2))+list(combinations(range(a,a+b),2))
            +list(zip(seq,seq[1:])))

if __name__=='__main__':
    for n in range(2,7):
        values=[(test(n,e),e)for e in graphs(n)]
        print(n,len(values),'graphs up to isomorphism')
        for q,title in enumerate(('balanced binary','all distinct')):
            best=max(b[q] for b,e in values)
            optimal=[e for b,e in values if b[q]==best]
            print(title,'maximum',best,'attained on',optimal,flush=True)
    for a,b,L in [(2,2,3),(2,3,2),(3,3,1),(3,3,2),(3,3,3),(3,4,2)]:
        T=test(a+b+L-1,barbell(a,b,L))
        print('barbell',a,b,L,'means',T,'(B,C) ~',*[float(t) for t in T],flush=True)
