#!/usr/bin/env python3
"""Replay in a fresh directory. Uses pdflatex, pdftotext and optional Node."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PAPERS = (
    "binary",
    "order",
    "formation",
    "cost",
    "channels",
    "comparison",
    "repetition",
)
ENV = dict(
    os.environ,
    OPENBLAS_NUM_THREADS="1",
    VECLIB_MAXIMUM_THREADS="1",
    OMP_NUM_THREADS="1",
    MKL_NUM_THREADS="1",
    PYTHONDONTWRITEBYTECODE="1",
)
if not __debug__:
    raise SystemExit("Run Python without -O.")


def run(command, folder):
    result = sp.run(command, cwd=folder, env=ENV, stdout=sp.PIPE, stderr=sp.STDOUT)
    if result.returncode:
        print(result.stdout[-2000:].decode(errors="replace"), file=sys.stderr)
        if str(command[-1]).endswith(".tex"):
            log = (folder / command[-1]).with_suffix(".log")
            if log.exists():
                print(log.read_text(errors="replace")[-1600:], file=sys.stderr)
        result.check_returncode()
    return result.stdout


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify():
    manifest = ROOT / "SHA256SUMS"
    if manifest.exists():
        entries = manifest.read_text().splitlines()
        for row in entries:
            digest, name = row.split("  ", 1)
            path = (ROOT / name).resolve()
            assert ROOT in path.parents and sha(path) == digest, name
        print(len(entries), "archive checksums verified")


def diagnostics(tmp):
    for name in [p.stem[6:] for p in sorted(ROOT.glob("check_*.py"))] + ["compare"]:
        if name == "compare":
            if not shutil.which("node"):
                print("Optional JavaScript test skipped because Node was not found.")
                continue
            command = ["node", "check_compare.cjs"]
            shutil.copyfile(ROOT / "compare.html", tmp / "compare.html")
        else:
            command = [sys.executable, "check_" + name + ".py"]
        shutil.copyfile(ROOT / command[1], tmp / command[1])
        output = run(command, tmp)
        log = ROOT / (name + "-check.txt")
        status = (
            "matches stored output"
            if log.exists() and output == log.read_bytes()
            else "passed, output differs or no stored log"
        )
        print(command[1], status)
        if "--same-logs" in sys.argv and status != "matches stored output":
            raise ValueError(command[1] + " output differs from the archived run")
        if "--verbose" in sys.argv:
            print(output.decode(), end="")


def papers(tmp):
    tex = os.getenv("PDFLATEX", "pdflatex")
    print(run([tex, "--version"], tmp).decode().splitlines()[0])
    for name in PAPERS:
        file = name + ".tex"
        shutil.copyfile(ROOT / file, tmp / file)
        for _ in range(3):
            run(
                [
                    tex,
                    "-halt-on-error",
                    "-no-shell-escape",
                    "-interaction=batchmode",
                    file,
                ],
                tmp,
            )
        log = (tmp / (name + ".log")).read_text(errors="replace")
        warnings = re.findall(
            r"^.*(?:Warning|Overfull|^!|Undefined control sequence).*$", log, re.M
        )
        assert not warnings, (file, warnings[:5])
        pages = re.search(r"Output written on .*?\((\d+) pages", log)
        assert pages, file
        msg = "clean three-pass build"
        if shutil.which("pdftotext"):

            def extract(folder):
                return run(["pdftotext", "-layout", name + ".pdf", "-"], folder)

            text = extract(tmp)
            assert b"??" not in text, file
            if (ROOT / (name + ".pdf")).is_file():
                if text == extract(ROOT):
                    msg += ", identical extracted text"
                else:
                    msg += ", extracted text differs from distributed PDF, check TeX and Poppler versions"
                    if "--same-text" in sys.argv:
                        raise ValueError(msg)
        elif "--same-text" in sys.argv:
            raise RuntimeError("pdftotext required with --same-text")
        print(name + ".pdf", pages.group(1), "pages,", msg)


if __name__ == "__main__":
    verify()
    with tempfile.TemporaryDirectory(prefix="q-review-") as d:
        tmp = Path(d)
        if "--papers-only" not in sys.argv:
            diagnostics(tmp)
        if "--tests-only" not in sys.argv:
            papers(tmp)
    print("Requested replay completed.")
