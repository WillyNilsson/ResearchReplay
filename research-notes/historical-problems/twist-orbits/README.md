# Multiplicity on quadratic twists of hyperelliptic curves

[Paper](orbits.pdf) · [LaTeX](orbits.tex) · [Example checks](check_orbits.py) · [Nine independent points](../nine-points/)

Willy Nilsson, with substantial AI assistance. Research draft, 31 December 2026. No claim of priority, peer review or formal verification.

For a fixed separable integer polynomial of degree at least five, how often does $d y^2=f(x)$ have exactly $k$ inequivalent rational points, counting only affine points with nonzero ordinates? We count signed squarefree $d$ with $0<|d|\le D$.

* **Conditional on the rational-point case of Vojta’s truncated inequality**, each exact multiplicity has a count that eventually stops growing, grows asymptotically as a positive multiple of $(\log D)^{r/2}$, or equals $cD^{2/b}$ with a power-saving error. The integral versions have a logarithm or $D^{1/b}$ in the two growing cases. These results are structural and need not be effective.
* **Sharp frequency for triples under the same hypothesis.** For exactly three rational classes, and also for at least three, the largest possible exponent is $1/(2g+1)$ for $g$ congruent to 1 modulo 3 and $1/(2g)$ otherwise. At least four orbits always cost a power relative to $D^{1/(2g)}$.
* **Unconditional** results include the classification for the degree-two substitutions asked about on page 13 of [Granville’s manuscript](https://dms.umontreal.ca/~andrew/PDF/hyperelliptics.pdf), for separable polynomials of degree at least five. There are examples of unbounded genus. Section 6 also proves lower bounds for the constructed pairs and triples by an elementary argument with primes. The matching upper estimates and asymptotics use the height inequality.

The earlier [TruthMines](https://github.com/tomato414941/truth-mines/blob/1f26020e20253e2e93a10f962be5e5cecd31fb46/TruthMines/ThreeOrbits/README.md) and [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/1eefbb030e7ad33a2de7fcc8382cd15939d50f8e/results/number-theory/granville-quadratic-twist-orbits) projects already disprove Granville’s two proposed orbit bounds. TruthMines already gives the same triple lower exponents. We have not rebuilt their developments. The conditional parts of this paper use [OpenAI’s Vojta manuscript, Theorem A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) as an external input.

Run `python3 check_orbits.py` with SymPy to verify polynomial identities, separability, degrees and odd branch counts for sixteen members of the families. These finite checks do not prove the general results.
