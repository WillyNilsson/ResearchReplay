"""Enumerate the complete tail intervals in millionths. No floating arithmetic."""
import os,subprocess,sys
# prefix n -> ratio (thousandths), lower cut and upper cap (millionths)
conf={1:(900,1000000,30000),2:(930,30000,28000),3:(900,28000,22000),
      4:(870,22000,24000),5:(830,24000,25000),6:(800,25000,38000),7:(760,38000,1000000)}
def bands(k,w):
 x={1:[63000],2:[480,640,820]}.get(k,[0,2000,4000,6000,8100])[:]
 f={1:116,2:117,7:118}.get(k,120)
 while x[-1]<(10200000 if k==7 else 750000):
  y=(x[-1]*f+500)//1000*10
  next_mult=(x[-1]//w+1)*w
  if k!=7 and next_mult<=5*w and 100*next_mult<=103*y:y=next_mult
  assert y>x[-1]
  x.append(y)
 return x
def call(k,lo,hi):
 b,c,w=conf[k]
 argv=list(map(str,['./verify',k,b,c,w,lo,hi]))
 p=subprocess.run(argv,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 print(' '.join(argv),flush=True)
 print(p.stdout.strip(),flush=True)
 if p.returncode:print('ERROR',*argv,p.returncode,flush=True)
 return int(p.returncode!=0)
if __name__=='__main__':
 errs=0
 for k in map(int,sys.argv[1:] or list(conf)):
  b,c,w=conf[k];X=bands(k,w)
  assert X[-1]>=(10200000 if k==7 else 750000)
  for lo,hi in zip(X,X[1:]):errs+=call(k,lo,hi)
 if errs:sys.exit(1)
