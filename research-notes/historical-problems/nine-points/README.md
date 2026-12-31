# Nine independent points on quadratic twists

[Paper](nine.pdf) · [LaTeX](nine.tex) · [Exact checks](check_nine.py)

Willy Nilsson, with substantial AI assistance. Research draft, 31 December 2026. No claim of priority, peer review or formal verification.

**Unconditional construction.** In each genus $9m-1$ with $m\ge2$ there is a fixed hyperelliptic curve with infinitely many positive quadratic twists having nine inequivalent rational points. The nine differences from their hyperelliptic conjugates are independent in the Jacobian. In genus eight the construction still gives nine orbits, with one relation and rank eight. The earlier [TruthMines](https://github.com/tomato414941/truth-mines/blob/1f26020e20253e2e93a10f962be5e5cecd31fb46/TruthMines/ThreeOrbits/README.md) and [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/1eefbb030e7ad33a2de7fcc8382cd15939d50f8e/results/number-theory/granville-quadratic-twist-orbits) constructions already give three orbits and disprove Granville’s rational orbit prediction.

The argument adds a rational point of order nine successively on an auxiliary elliptic curve. The trace of its abscissa is unchanged. Pulling back a double cover along the trace produces all nine points at once. A Vandermonde determinant controls their independence before specialization.

* Section 3 gives an unconditional lower bound of order at least $(\log D)^{1/4-\epsilon}$ for the indicated twists, using character sums for elliptic parameters.
* Section 4 obtains an asymptotic $c_m(\log D)^2$ for the particular family from four independent generators. **Only this exact count and the rigidity assertion in Section 4 use** the [OpenAI Vojta manuscript, Theorem A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) as an external hypothesis.
* Section 6 certifies a particular genus-17 twist with $d=306060158153201849$. Nine different abscissae are given there. Three quadratic covariants exclude projective symmetries and a separate two-descent proves independence for this twist. Rank **at least** nine is asserted for its Jacobian.

Run `python3 check_nine.py` with Python 3.10+ and SymPy. It checks [Fisher’s elliptic input](https://web.math.pmf.unizg.hr/~duje/tors/z9.html), twelve test fibers, the explicit example, the covariant determinant, irreducibility reductions and the nine local rows. The proofs of the infinite statements are in the paper.
