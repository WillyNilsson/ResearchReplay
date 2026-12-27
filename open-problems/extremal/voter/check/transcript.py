"""Audit an entire run's interval coverage and terminal success lines.
This checks the shape of the transcript. The C++ verifier must still be run.
"""
from pathlib import Path
import math
import re
import sys
CONFIG = (
    (1,900,1000000,30000,63000,18),
    (2,930,30000,28000,480,48),
    (3,900,28000,22000,0,32),
    (4,870,22000,24000,0,32),
    (5,830,24000,25000,0,32),
    (6,800,25000,38000,0,32),
    (7,760,38000,1000000,0,48),
)
def require(c,what):
    if not c:
        raise ValueError(what)
def parse(path):
    body = Path(path).read_text().strip()
    require(body.startswith('./verify '),str(path)+' has no initial command')
    for item in re.split(r'^\.\/verify ',body,flags=re.M)[1:]:
        lines=item.strip().splitlines()
        k,b,c,w,lo,hi=map(int,lines[0].split())
        start=re.fullmatch(r'n=(\d+) N=(\d+) W=(\d+) T=(\d+)\.\.(\d+) tested=(\d+) pending=(\d+) .*',lines[1])
        require(start,lines[1])
        k0,nbins,w0,u,v,count,pending=map(int,start.groups())
        require((k0,w0,u,v)==(k,w,lo,hi),lines[1])
        require(0<=pending<=count and lo<hi,lines[1])
        done=re.fullmatch(r'UNRESOLVED=0 cpu=([0-9.e+-]+)',lines[-1])
        require(done,lines[-1])
        require(item.count('UNRESOLVED')==1 and 'ERROR' not in item and 'unresolved x=' not in item,lines[0])
        yield (k,b,c,w,lo,hi,nbins,count,float(done.group(1)),item.strip())
def audit(paths):
    rows=sorted(x for path in paths for x in parse(path))
    total=0
    tallied=0
    previous_cap=None
    for k,b,c,w,start,num in CONFIG:
        require(previous_cap is None or c==previous_cap,k)
        previous_cap=w
        pos=start
        nb=0
        value=10**9
        while value>c*1000:
            value=max(c*1000,value*b//1000)
            nb+=1
        nb=max(1,nb)
        counts=math.comb(nb+k-2,k-1)
        intervals=[x for x in rows if x[0]==k]
        require(len(intervals)==num,k)
        for k0,b0,c0,w0,lo,hi,n0,nn,_,_ in intervals:
            require((k0,b0,c0,w0,lo,n0,nn)==(k,b,c,w,pos,nb,counts),(k,pos,lo))
            pos=hi
            total+=nn
            tallied+=1
        require(pos>=(10200000 if k==7 else 750000),(k,pos))
        print(f'n={k} bands={num} bins={nb} cells/interval={counts} range={start}..{pos}')
    require(len(rows)==tallied==242 and total==1736578,(len(rows),total))
    print('All 242 intervals cover the required ranges, with',total,'base cells and no unresolved cases.')
    return rows
if __name__=='__main__':
    audit(sys.argv[1:] or ['intervals.txt'])
