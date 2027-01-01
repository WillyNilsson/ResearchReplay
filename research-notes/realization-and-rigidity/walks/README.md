# A walk sum and an antiperiodic Hill gap

Willy Nilsson, with substantial AI assistance. Research draft, January 2027. No claim of priority or independent verification.

The [six-page paper](walks.pdf) has [standalone LaTeX source](walks.tex). The mathematical arguments require no other expedition notes. The motivating question is [Djakov and Mityagin, Question 6](https://arxiv.org/pdf/1210.0835v1#page=5).

For odd $n=2m+1$, $m\ge2$, Theorem 1 gives the exact weighted sum of admissible walks from $-n$ to $n$ with steps $-2,4$ and exactly three negative steps. The sum is asymptotic to $3/(4096\cdot4^m m^6 (2m)!)$. This rules out the proposed alternative lower bound $C^m/m!$ for any positive $C$.

Theorem 2 gives the spectral conclusion that motivated that lower bound. For fixed nonzero complex $a,b$, the Hill operator with potential $a e^{-2ix}+b e^{4ix}$ has no Schauder basis of antiperiodic root functions. The result includes a leading asymptotic for the odd spectral splitting and the individual projection norms. The proof uses a periodic exponential gauge, a Schur complement and reciprocal Floquet multipliers. The walk identity follows from the same mechanism at small coupling.

## Reproducing the checks

~~~sh
pdflatex -halt-on-error walks.tex
pdflatex -halt-on-error walks.tex
python3 -B walks_check.py
python3 -B walks_numeric.py
~~~

The [exact walk recurrence](walks_check.py) uses the Python standard library. The [numerical Fourier calculation](walks_numeric.py) uses mpmath, tested with 1.3.0. Compare with the [recorded run](walks_check.txt). The recurrence tests all $1\le m\le120$ including the separate value for $m=1$. The numerical test uses two truncations of the original operator at $a=1,b=-4$ and 290 decimal digits. The estimates are illustrative, with no error enclosure. The paper does not rely on either computation.

The comparison also checked [Anahtarcı (2026)](https://arxiv.org/abs/2611.41296v1), which treats the different frequencies $-2,2$ and Dirichlet deviations. The references include the posing of the question and two primary papers on the underlying spectral problem. This targeted comparison cannot rule out another resolution.
