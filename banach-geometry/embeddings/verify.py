"""Rebuild all included manuscripts and check their texts against the archived PDFs."""

from pathlib import Path
import hashlib
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def text(pdf):
    # Exclude only the decorative running header, footer and page number.
    data = subprocess.check_output([
        'pdftotext', '-layout', '-r', '72', '-x', '0', '-y', '53',
        '-W', '612', '-H', '685', str(pdf), '-'
    ])
    return [b' '.join(page.split()) for page in data.split(b'\f') if page.strip()]


def check():
    for record in (ROOT / 'SHA256SUMS.txt').read_text().splitlines():
        digest, rel = record.split('  ', 1)
        if hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() != digest:
            raise SystemExit(f'File changed: {rel}')
    with tempfile.TemporaryDirectory() as tmp:
        for pdf in sorted((ROOT / 'papers').glob('*.pdf')):
            command = [
                'pdflatex', '-interaction=nonstopmode', '-halt-on-error',
                '-file-line-error', '-no-shell-escape', '-output-directory=' + tmp,
                pdf.stem + '.tex'
            ]
            for _ in range(3):
                run = subprocess.run(command, cwd=ROOT / 'source',
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if run.returncode:
                    raise SystemExit(run.stdout[-2000:].decode(errors='replace'))
            if re.search(rb'undefined (references|citations)|multiply defined', run.stdout):
                raise SystemExit(f'Check cross-references in {pdf.stem}.tex')
            pages = text(Path(tmp) / pdf.name)
            if pages != text(pdf):
                raise SystemExit(f'Body text or pagination differs for {pdf.name}. '
                                 'Check tool versions and line breaks.')
            print(f'{pdf.name}: {len(pages)} pages, body text matches', flush=True)


if __name__ == '__main__':
    check()
