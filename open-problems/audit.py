"""Check the two research manifests and map recorded Lean replays to source files.

Run with Python 3.10+ and the standard library. The default does no network I/O.
For a fresh kernel replay, use the verify.py in each Lean package.
"""
from pathlib import Path
import hashlib
import re

HERE = Path(__file__).resolve().parent
BOREL = HERE.parent / "proofatlas" / "borel"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_manifest(folder):
    files = set()
    for line in (folder / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        value, name = line.split("  ", 1)
        path = folder / name
        require(path.resolve().is_relative_to(folder) and path not in files, name)
        require(path == path.resolve(), name)
        require(path.is_file() and not path.is_symlink(), name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == value, name)
        files.add(path)
    return files


def audit_package(directory, files):
    name = directory.parent.name if directory.name == "lean" else directory.name
    transcript = directory / ("verification.txt" if directory == BOREL else "replay.txt")
    require(transcript in files and directory / "verify.py" in files, name)
    text = transcript.read_text(encoding="utf-8")
    modules = {
        ".".join(p.relative_to(directory).with_suffix("").parts)
        for p in files if p.is_relative_to(directory) and p.suffix == ".lean"
    }
    replayed = re.findall(r"^replaying (\S+)$", text, re.MULTILINE)
    require(set(replayed) == modules and len(replayed) == len(modules) > 0, name)
    require(f"All {len(modules)} local modules built and replayed." in text, name)
    require("sorryAx" not in text and "Traceback (" not in text, name)
    require("Lean (version 4.28.0," in text, name)
    reports = re.findall(r"depends on axioms: \[([^\]]*)\]", text)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    require(reports and all(set(report.split(", ")) <= allowed for report in reports), name)
    print(f"  {name:<16s} {len(modules):3d} modules, {len(reports):2d} recorded axiom lists")
    return len(modules)


def main():
    files = verify_manifest(HERE) | verify_manifest(BOREL)
    papers = sorted(p for p in files if p.suffix == ".pdf" and p.with_suffix(".tex") in files)
    print("Matching SHA-256 digests for", len(files), "files in the two manifests.")
    print("Manuscript and source pairs:", len(papers))
    packages = sorted(p.parent for p in files if p.name == "verify.py")
    counts = [audit_package(package, files) for package in packages]
    print(f"{len(packages)} Lean projects and {sum(counts)} modules counted by project.")
    print("Checked recorded transcripts against source inventories. No proofs were rerun.")
    print("See VERIFICATION.md for scope and fresh replay instructions.")


if __name__ == "__main__":
    main()

