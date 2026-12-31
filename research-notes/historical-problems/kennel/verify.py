"""Build and compare Kennel Puzzle verification programs with the recorded outputs."""

import argparse
import difflib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def compare(stem, command):
    print(f'Running {stem}', flush=True)
    observed = subprocess.run(command, cwd=HERE, check=True, text=True,
                              stdout=subprocess.PIPE).stdout
    reference = (HERE / f'{stem}.txt').read_text(encoding='utf-8')
    if observed != reference:
        print(''.join(difflib.unified_diff(reference.splitlines(True),
                                           observed.splitlines(True),
                                           fromfile='recorded', tofile='observed')))
        raise SystemExit(f'Output mismatch for {stem}')
    print(f'{stem} passed', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all', action='store_true',
                        help='also run the larger reverse count and both midpoint searches')
    args = parser.parse_args()
    compare('witnesses', [sys.executable, 'witnesses.py'])
    names = ['reverse', 'count'] + (['reverse-count', 'meet'] if args.all else [])
    with tempfile.TemporaryDirectory() as work:
        for stem in names:
            exe = str(Path(work).resolve() / stem)
            subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17',
                            stem + '.cpp', '-o', exe], cwd=HERE, check=True)
            compare(stem, [exe])
    print('All requested checks passed.')


if __name__ == '__main__':
    main()
