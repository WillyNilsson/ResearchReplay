"""Check complete voter-model runs and compare their non-timing fields.

This compares transcripts. It does not execute the C++ proof or establish the
mathematical reduction. Run from this directory, e.g. python3 compare.py.
"""
from pathlib import Path
import contextlib
import io
import re
import sys
import transcript

base = Path(__file__).resolve().parent


def read(files):
    with contextlib.redirect_stdout(io.StringIO()):
        rows = transcript.audit(files)
    return {
        row[:8]: re.sub(r"\b(?:cpu|sec)=[0-9.e+-]+", "", row[-1])
        for row in rows
    }


def main():
    original = read([base / "intervals.txt"])
    names = sys.argv[1:] or ["replication.txt", "ubsan.txt"]
    for name in names:
        data = read([base / name])
        if original.keys() != data.keys():
            raise ValueError(f"{name} uses different intervals or base counts")
        diff = [k for k in data if data[k] != original[k]]
        if diff:
            raise ValueError(f"{name} has {len(diff)} mismatches starting at {diff[0]}")
        print(f"{name} matches all {len(data)} intervals apart from timing fields.")


if __name__ == "__main__":
    main()

