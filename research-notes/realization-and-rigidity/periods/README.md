# Reading and checking the rigidity draft

Willy Nilsson, with substantial AI assistance. Research draft, January 2027. No claim of priority or independent verification.

The [six-page paper](rigidity.pdf) has [standalone LaTeX source](rigidity.tex) and a [Markdown version](rigidity.md). Neither result needs another expedition draft.

- Theorem 1 concerns a *single* formal change of parameter identifying two independent formal Riccati periods. The tori have commensurable lattices in one complex coordinate. Residues of all the Riccati coefficients must vanish. The proof includes arbitrary even-at-each-pole potentials of finite pole order. It does not claim that the potentials themselves agree.
- Theorem 2 is a separate entire-function result. It needs the uniform cosh asymptotic in (9) in all directions. It identifies the ratio of the two periods up to the specified signs, and shows every local analytic reparametrization matching the ordered trace pair is affine in squared energy. Pointwise coincidences do not suffice. The free example at the end of §4 exhibits infinitely many coincidences of unbounded energy difference.
- The [finite checks](rigidity_check.py) compare the Riccati recurrence with the integral recursion, including the Catalan leading terms, and test the shift of energy, Borel reversion and composition. They use the standard Python library. They provide no test of global analytic continuation or of the Phragmén–Lindelöf argument.

Run these commands from the directory containing the files, with standard TeX Live packages including Palatino and microtype.

~~~sh
pdflatex -halt-on-error rigidity.tex
pdflatex -halt-on-error rigidity.tex
python3 -B rigidity_check.py
~~~

Compare the Python output with [the recorded run](rigidity_check.txt). The five papers listed in the PDF were checked at the indicated passages for context. The comparison is targeted and cannot establish historical priority.
