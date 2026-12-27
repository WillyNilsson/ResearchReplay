"""Rebuild the local Lean modules from source and replay with leanchecker.

Run inside the package with mathlib available, e.g. lake env python3 verify.py.
No files are fetched. The supplied package contains no compiled Lean modules.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

base = Path(__file__).resolve().parent
os.chdir(base)
os.environ["LEAN_NUM_THREADS"] = "2"
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.28.0," not in version:
    raise RuntimeError("The study uses Lean 4.28.0")
print(version, flush=True)
files = sorted(Path("Cube").glob("*.lean")) + [Path("Cube.lean")]
modules = {".".join(p.with_suffix("").parts): p for p in files}
deps = {}
for m, p in modules.items():
    text = p.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", text):
        raise ValueError(f"{p} contains an excluded declaration or proof token")
    deps[m] = re.findall(r"^import (Cube(?:\.\w+)+)$", text, re.M)

def compile_module(m):
    if m in done:
        return
    for d in deps[m]:
        compile_module(d)
    f = modules[m]
    target = tmp / f.with_suffix(".olean")
    target.parent.mkdir(exist_ok=True, parents=True)
    print("Checking", f, flush=True)
    result = subprocess.run(["lean", "-DwarningAsError=true", "-o", target, f],
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout.strip(), flush=True) if result.stdout else None
    result.check_returncode()
    if "sorryAx" in result.stdout:
        raise ValueError(m)
    if m == "Cube":
        for key in ['Cube.Isometric.attains', 'Cube.Isometric.support', 'Cube.Ray.incidence', 'Cube.half_dense', 'Cube.Isometric.chamber_bound', 'Cube.Table.sparse_bound', 'Cube.eventual_eighth', 'Cube.Rounding.Stable.lifting', 'Cube.Rounding.Stable.isometry', 'Cube.Rounding.states_stable', 'Cube.Rounding.card_states', 'Cube.lattice_upper', 'Cube.minCard_upper', 'Cube.sizes', 'Cube.Chord.count', 'Cube.Chord.vertex_bound', 'Cube.Flux.compare', 'Cube.Flux.cross_ratio']:
            if f"'{key}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in result.stdout:
                raise RuntimeError(f"Unexpected axiom report for {key}")
    done.add(m)

with tempfile.TemporaryDirectory() as output:
    tmp = Path(output)
    old = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    paths = [p for p in old if p and not (Path(p)/"Cube"/"Imports.olean").exists()]
    os.environ["LEAN_PATH"] = os.pathsep.join([str(tmp), *paths])
    done = set()
    compile_module("Cube")
    if done != set(modules):
        raise RuntimeError("Unreachable source file")
    print("Replaying project declarations using the Lean kernel.", flush=True)
    result = subprocess.run(["leanchecker", "--verbose", "Cube"], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout.strip(), flush=True)
    result.check_returncode()
    if not done <= set(re.findall(r"^replaying (Cube[.\w]*)$", result.stdout, re.M)):
        raise RuntimeError("Replay did not include every project module")
    print("All", len(done), "local modules built and replayed.")
    print('Theorem dependency audit passed.')
