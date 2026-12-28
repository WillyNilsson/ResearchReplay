"""Check the self-contained manuscript, a fresh typeset copy and the finite diagnostics."""
from pathlib import Path
import tempfile, subprocess, re, sys, os, shutil
root = Path(__file__).resolve().parent
engine = shutil.which('pdflatex') or 'pdflatex'
src=(root/'distortion.tex').read_text()
bib=re.findall(r'\\bibitem\{(.*?)\}',src)
cites={k for group in re.findall(r'\\cite(?:\[[^\]]*\])?\{(.*?)\}',src) for k in group.split(',')}
assert len(bib)==len(set(bib)) and cites==set(bib), set(bib)^cites
print(len(cites),'distinct citations and matching bibliography keys')
assert subprocess.check_output([sys.executable,str(root/'checks.py')])==(root/'checks.txt').read_bytes()
print('Exact checks reproduced')
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    shutil.copyfile(root/'distortion.tex',d/'distortion.tex')
    for _ in range(3):
        subprocess.run([engine,'-no-shell-escape','-halt-on-error','-interaction=batchmode','distortion.tex'],cwd=d,check=True,stdout=subprocess.DEVNULL)
    log=(d/'distortion.log').read_text(errors='replace')
    assert not re.search('Warning|Overfull|undefined references',log)
    def extract(path):
        return subprocess.check_output(['pdftotext','-layout',str(path),'-'])
    txt=extract(d/'distortion.pdf')
    assert txt==extract(root/'distortion.pdf') and b'??' not in txt
    print('Clean TeX rebuild and extracted PDF text match.',txt.count(b'\x0c'),'pages.')
