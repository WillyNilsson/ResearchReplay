#!/usr/bin/env bash
# From the pinned gln checkout, use lake env bash /path/to/this/replay.sh
# after obtaining the pinned mathlib cache. See README.md.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[ "$(git rev-parse HEAD)" = 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474 ]
git diff --exit-code HEAD -- Challenge.lean comparator.json lean-toolchain lake-manifest.json lakefile.toml
lean --version | grep -F 'version 4.34.1'
python3 - <<'PY'
from pathlib import Path
import hashlib, json
assert hashlib.sha256(Path("Challenge.lean").read_bytes()).hexdigest() == \
    "7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d"
manifest = json.loads(Path("lake-manifest.json").read_text())
assert [p['rev'] for p in manifest['packages'] if p['name']=='mathlib'] == \
    ['d13f23b723b8a846827a245b89c10fc7d3f11612']
PY
tmp=$(mktemp -d)
printf 'Temporary build directory %s\n' "$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
lean -j2 --tstack=400000 -o "$tmp/Challenge.olean" Challenge.lean >"$tmp/spec.log" 2>&1 ||
    { tail -n 40 "$tmp/spec.log"; exit 1; }
for file in Common TraceCommon; do
    lean -j2 --tstack=80000 -R "$here" -o "$tmp/$file.olean" "$here/$file.lean" |
        tee "$tmp/$file.txt"
done
python3 - "$tmp" <<'PY'
from pathlib import Path
import json, sys
tmp = Path(sys.argv[1])
log=(tmp/'Common.txt').read_text()
assert log.count("depends on axioms")==2 and log.count("sorryAx")==2
known = set(json.loads(Path('comparator.json').read_text())['theorem_names'])
rows = (tmp/'TraceCommon.txt').read_text().splitlines()
sections = [i for i,x in enumerate(rows) if x.startswith('Additional direct placeholder')]
assert len(sections)==1
names = [x.strip() for x in rows if x.startswith('  ')]
assert len(set(names)) == len(names) == 157
assert {n for n in names if n.startswith('Results.')} == {'Results.words','Results.galois_to_automorphic'}
assert not set(names)-known, sorted(set(names)-known)
print('All 157 direct placeholder references reported are named by the comparator.')
print('This tests the interface against the specification. It does not check the upstream proofs.')
PY
