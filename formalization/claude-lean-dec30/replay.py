"""Replay the source modules in a clean directory with the project's pinned Lake environment."""
from pathlib import Path
import tempfile, hashlib, subprocess, sys, os, re, json, shutil
root=Path(__file__).resolve().parent
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
for s in (root/'SHA256SUMS').read_text().splitlines():
    d,p=s.split('  ',1)
    if sha(root/p)!=d:raise SystemExit('Hash mismatch: '+p)
entries=json.loads((root/'modules.json').read_text())
selected=sys.argv[1:] or list(entries)
if not selected or any(n not in entries for n in selected):raise SystemExit('Choose a name from modules.json')
env=os.environ.copy()
env['LEAN_NUM_THREADS']='1'
env['LEAN_PATH']=os.pathsep.join(str((root/p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep))
version=subprocess.check_output(['lean','--version'],text=True,env=env)
if '4.36.0' not in version:raise SystemExit('Check Lean version: '+version)
def replay(work):
    env['LEAN_PATH']=str(work)+os.pathsep+env['LEAN_PATH']
    def cmd(*args):
        r=subprocess.run(args,env=env,cwd=work,capture_output=True,text=True)
        s=r.stdout+r.stderr
        if r.returncode:print(s);r.check_returncode()
        return s
    seen=set()
    def one(name):
        if name in seen:return
        m=entries[name]
        for dep in m['dependencies']:one(dep)
        source=root/(name+'.lean')
        if not re.fullmatch('[A-Za-z][A-Za-z0-9_]+',name) or sha(source)!=m['sha256']:raise ValueError(name)
        shutil.copyfile(source,work/source.name)
        flags=['-j1','-DmaxHeartbeats=0','-M3500']
        c=cmd('lean',*flags,'-o',name+'.olean',source.name)
        if 'sorryAx' in c or 'declaration uses' in c and 'sorry' in c:raise RuntimeError('Unproved declaration in '+name)
        a=(root/'audit.template').read_text().replace('import Probe\n','import '+name+'\n').replace(chr(96)+'Probe ',chr(96)+name+' ')
        (work/'ModuleAudit.lean').write_text(a)
        o=cmd('lean',*flags,'ModuleAudit.lean')
        if re.findall('AUDIT COMPLETE ([0-9]+)',o)!=[str(m['checked'])]:raise RuntimeError('Audit mismatch for '+name)
        if 'replaying '+name not in cmd('leanchecker','-v',name):raise RuntimeError('Missing kernel replay for '+name)
        print(name,'passed',m['checked'],'theorem declarations',flush=True)
        seen.add(name)
    for n in selected:one(n)
with tempfile.TemporaryDirectory() as d:replay(Path(d))
