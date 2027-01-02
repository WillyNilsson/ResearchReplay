#!/usr/bin/env python3
"""Replay the restriction-kernel papers one process at a time, offline.

Run from the directory containing README.md. Only check programs and
TeX files listed in its command block are selected. Run on a trusted
checkout. This executes the named Python and PARI/GP source files.
"""
import argparse
import collections
import difflib
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def fail(msg):
    raise SystemExit(msg)


def collect():
    readme = Path("README.md").read_text()
    tasks = []
    count = collections.Counter()
    if "## Reproduction" not in readme:
        fail("No reproduction section in README.md")
    for line in readme.split("## Reproduction", 1)[1].splitlines():
        if line.startswith(("python3 ", "gp ")):
            m = re.fullmatch(r"(python3 -I|gp -fq|gp -q -f) ([\w-]+\.(?:py|gp)) > "
                             r"(\w+\.txt)( 2>&1)? && diff -u ([\w-]+\.txt) \3",line)
            if not m:
                fail("Unrecognized verification command: "+line)
            cmd, source, _, merged, expected = m.groups()
            if (source.endswith(".py") != cmd.startswith("python3")) or source.startswith("-"):
                fail("Mismatched command for "+source)
            count[source] += 1
            tasks.append((source, cmd.split(), expected, bool(merged)))
        elif line.startswith("tectonic "):
            if not re.fullmatch(r"tectonic [\w-]+\.tex",line):
                fail("Unrecognized typesetting command: "+line)
            source = line.split()[1]
            if source.startswith("-"):
                fail("Invalid filename "+source)
            count[source] += 1
            tasks.append((source, ["tectonic","--only-cached","--keep-logs"], None, True))
    files = {f.name for pat in ("*.tex", "*.gp", "check*.py","verify_571.py") for f in Path(".").glob(pat)}
    if files - set(count):
        print("Additional local files outside manifest:",sorted(files - set(count)))
    if set(count) - files or any(n != 1 for n in count.values()):
        fail("Missing, repeated or unexpected tasks: "+str((files ^ set(count),[s for s,n in count.items() if n != 1])))
    if not tasks:
        fail("Empty reproduction section")
    return tasks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true",help="also compile TeX and compare extracted text against the distributed PDFs")
    parser.add_argument("--only", nargs="+",help="only these programs or TeX filenames")
    args = parser.parse_args()
    tasks = collect()
    if args.only:
        unknown = set(args.only) - {s for s,*_ in tasks}
        if unknown:
            fail("Unknown file: "+str(sorted(unknown)))
        if any(s.endswith(".tex") for s in args.only) and not args.build:
            fail("Use --build to check a TeX file")
    if args.build:
        for tool in ("pdftotext","tectonic"):
            if not shutil.which(tool):
                fail("Missing "+tool)
    stats = collections.Counter()
    errors = []
    for source, cmd, expected, merged in tasks:
        if args.only and source not in args.only:
            continue
        if not expected and not args.build:
            continue
        kind = source.split(".")[-1]
        if kind == "py":
            cmd[0] = sys.executable
        if not shutil.which(cmd[0]):
            fail("Missing "+cmd[0])
        ok = False
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            if expected:
                ref = Path(expected).read_bytes()
                p = subprocess.run(cmd+[source], stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT if merged else subprocess.PIPE)
                new = p.stdout
                ok = p.returncode == 0 and not p.stderr and new == ref
                if p.returncode:
                    print("Exit code",p.returncode)
                if p.stderr:
                    print(p.stderr.decode(errors="replace")[:2000])
            else:
                shutil.copyfile(source,folder / source)
                p = subprocess.run(cmd+[source], cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if p.returncode:
                    print("FAIL", source, p.stdout.decode(errors="replace")[-2000:])
                    errors.append(source)
                    continue
                log = (folder / Path(source).with_suffix(".log")).read_text(errors="replace")
                warnings = [s for s in log.splitlines() if re.search(r"undefined|^!|Overfull|Missing character",s)]
                if warnings:
                    print("diagnostics",source, warnings[:6])
                def extract(pdf):
                    return subprocess.check_output(["pdftotext","-layout",str(pdf),"-"])
                pdf = Path(source).with_suffix(".pdf")
                ref,new = extract(pdf),extract(folder / pdf)
                ok = new == ref and not warnings
            if not ok:
                errors.append(source)
                patch = difflib.unified_diff(ref.decode(errors="replace").splitlines(True),new.decode(errors="replace").splitlines(True))
                print("".join(patch)[:1800])
            else:
                stats[kind] += 1
            print("PASS" if ok else "FAIL",source,hashlib.sha256(new).hexdigest(),flush=True)
    print("MATCHES",dict(stats))
    if errors:
        fail("FAILURES "+", ".join(errors))


if __name__ == "__main__":
    main()
