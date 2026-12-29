"""Direct finite strip path enumeration, independent of the analytic formula."""
from functools import lru_cache
from collections import defaultdict
from math import sqrt,sin,pi
rho=1/sqrt(2+sqrt(2))
def measure(n,L,top):
    S,T=-2,-1
    @lru_cache(None)
    def step(state,sm,tm):
        left=set(x for pair in state for x in pair)
        if tm and T in left: return []
        rows=[]
        for mask in range(1<<n):
            def blocks():
                if sm: yield (S,0)
                if tm: yield (T,(2*n-1) if top else 0)
                for i in range(n):
                    if i in left: yield (i+2*n,2*i)
                    if mask&(1<<i): yield (3*n+i,2*i+1)
            edges=list(blocks())
            occ=[0]*(2*n)
            for x,y in edges: occ[y]+=1
            prev=0
            ok=True
            for i in range(2*n):
                h=prev+occ[i]
                if h>2: ok=False; break
                if h==1: edges.append((i,i+1))
                prev=h%2
                occ[i]=int(h>0)
            if prev or not ok: continue
            def incoming(i):return 2*n+i if i>=0 else i
            for a,b in state: edges.append((incoming(a),incoming(b)))
            adj=defaultdict(list)
            for a,b in edges:adj[a].append(b);adj[b].append(a)
            if any(len(ns)>2 for ns in adj.values()):continue
            members=[]
            def lab(z):return z if z<0 else z-3*n
            for v in list(adj):
                if v not in adj or len(adj[v])!=1:continue
                a=v;prev=None
                while v in adj:
                    c=[q for q in adj.pop(v) if q!=prev]
                    if not c:break
                    prev,v=v,c[0]
                members.append(tuple(sorted((lab(a),lab(v)))))
            if adj: continue
            if (S,T) in members and len(members)!=1:continue
            rows.append((tuple(sorted(members)),rho**sum(occ)))
        return rows
    res=0
    data={():1}
    for j in range(-L,L+1):
        nxt=defaultdict(float)
        for state,p in data.items():
            for tm in range(2 if top or j>0 else 1):
                for out,q in step(state,int(j==0),tm):
                    w=q*p*(j if tm and not top else 1)
                    if out==((-2,-1),):res+=w
                    else:nxt[out]+=w
        data=nxt
    return res
if __name__=='__main__':
    for n in range(1,7):
        B=measure(n,150,True)
        m=measure(n,150,False)
        print(n,m,B,2*sin(3*pi/8)*m/(B*n*sqrt(3)/2),flush=True)
