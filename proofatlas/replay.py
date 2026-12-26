"""Run both local checks and compare every line of their standard output."""
import difflib
import json
from pathlib import Path
import subprocess
import sys

def main():
    root=Path(__file__).resolve().parent
    config=json.loads((root/'certxiv.json').read_text())
    for item in config['checks']:
        script=root/item['run']
        result=subprocess.run([sys.executable,'-I',str(script)],cwd=root,
                              timeout=item['timeout_seconds'],check=True,
                              stdout=subprocess.PIPE,text=True)
        reference=script.with_name('expected.txt').read_text()
        if result.stdout!=reference:
            diff=difflib.unified_diff(reference.splitlines(),result.stdout.splitlines(),
                                      'expected','actual',lineterm='')
            raise SystemExit('\n'.join(diff))
        print(f"PASS {item['run']} matches the entire recorded output.")

if __name__=='__main__':
    main()
