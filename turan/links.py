"""Enumerate permissible links by branching on each forbidden triangle."""
from itertools import combinations
def optimum(m):
    vertices=range(3*m)
    edges=list(combinations(vertices,2))
    forbidden=[]
    for T in combinations(vertices,3):
        classes=[v//m for v in T]
        if len(set(classes))==3 or any(classes.count(i)==2 and (i+1)%3 in classes for i in range(3)):
            forbidden.append(sum(1<<edges.index(e) for e in combinations(T,2)))
    best=len(edges)
    def visit(holes,remaining):
        nonlocal best
        if holes>=best:return
        if not remaining:
            best=holes
            return
        union=0;packing=0
        for f in remaining:
            if not f&union:
                union|=f
                packing+=1
        if holes+packing>=best:return
        t=remaining[0]
        while t:
            b=t&-t
            visit(holes+1,[f for f in remaining if not f&b])
            t-=b
    visit(0,forbidden)
    return len(edges)-best
for m in range(1,4):
    result=optimum(m)
    assert result==(5*m*m-m)//2
    print(m,result,'optimal link')
