#!/usr/bin/env bash
# Run from the project root, after obtaining the Mathlib cache.
set -euo pipefail
mkdir -p logs .lake
{
  lean --version
  lake --version
  for tool in lean leanexport leanchecker lean4lean; do sha256sum "$(command -v "$tool")"; done
  python3 -c 'import json; [print(p["name"], p["rev"]) for p in json.load(open("lake-manifest.json"))["packages"]]'
} | tee logs/versions.log
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide)\b' Nilsson/*.lean Nilsson.lean Audit.lean; then
  exit 1
fi
echo 'Source scan passed'
lake build 2>&1 | tee logs/build.log
lake env lean Audit.lean 2>&1 | tee logs/statements.log
python3 - <<'PY'
import re
names = [line.split()[2] for line in open("Audit.lean") if line.startswith("#print axioms ")]
text = open("logs/statements.log").read()
checked = re.findall(r"^'(Nilsson\.[^']+)' depends on axioms: \[([^\]]*)\]$",text,re.M)
pure = re.findall(r"^'(Nilsson\.[^']+)' does not depend on any axioms$",text,re.M)
assert len(set(names)) == len(names) == len(checked) + len(pure)
assert set(names) == {name for name, _ in checked}.union(pure)
for name, ax in checked:
    assert set(a.strip() for a in ax.split(",")) <= {"propext","Classical.choice","Quot.sound"}, (name,ax)
print("Axiom audit passed for", len(names), "declarations")
PY
mapfile -t roots < <(awk '/^#print axioms / {print $3}' Audit.lean)
mapfile -t modules < <(awk '/^public import Nilsson\./ {print $3}' Nilsson.lean)
test "${#modules[@]}" -eq "$(find Nilsson -name '*.lean' | wc -l)"
# Keep each module replay in its own process. Passing all the module names
# to one leanchecker process crashed with this toolchain in Cloud.
{
  printf '%s\n' "${modules[@]}" | lake env xargs -n1 -P2 bash -ec '
    echo "leanchecker -v $1"
    leanchecker -v "$1"
  ' _
  echo 'Module replay passed'
} 2>&1 | tee logs/modules.log &
modules_pid=$!
{
  echo "lake env leanexport Nilsson -- ${roots[*]}"
  lake env leanexport Nilsson -- "${roots[@]}" > .lake/proofs.ndjson
  wc -c .lake/proofs.ndjson
  sha256sum .lake/proofs.ndjson
} 2>&1 | tee logs/export.log
{
  echo 'lean4lean --import .lake/proofs.ndjson'
  time lean4lean --import .lake/proofs.ndjson
  echo 'Independent replay passed'
} 2>&1 | tee logs/independent.log &
replay=$!
{
  echo 'leanchecker --from-export .lake/proofs.ndjson'
  time leanchecker --from-export .lake/proofs.ndjson
  echo 'Kernel export replay passed'
} 2>&1 | tee logs/kernel.log
wait "$replay"
wait "$modules_pid"
for m in "${modules[@]}"; do grep -Fxq "replaying $m" logs/modules.log; done
echo 'All checks passed'
