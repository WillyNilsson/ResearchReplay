# Very free curves and principal polarizations in positive characteristic

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Paper](free.pdf) · [LaTeX source](free.tex) · [Finite checks](check_free.py)

## Results proposed for review

For smooth projective **separably rationally connected threefolds**, the canonical polarization of the second algebraic representative is principal in every characteristic. In positive characteristic the correspondence comparison also identifies the entire integral degree-one Dieudonné module with degree-three crystalline cohomology modulo torsion, after twist. The result allows crystalline torsion and includes characteristic two.

The [unirational examples](../incidence-kernel/) show that the principal conclusion fails under rational chain connectedness alone. The normalization is the negative cup convention of [Benoist and Wittenberg](https://doi.org/10.14231/AG-2020-025). The proof uses the uniruled case of [integral incidence](../incidence/), which has its own positivity proof. Our comparison with [Achter, Casalaina-Martin and Vial](https://arxiv.org/abs/2007.07470v2) concerns the linked version. We do not assume the pure-inseparability assertion there.

The geometric test works in **every dimension at least three** for smooth projective separably rationally connected varieties over an algebraically closed field. Families of very free rational curves detect the classes in $H^1(X,\Omega_X^r)$ for every $r\ge 2$. At $r=2$, pullback to finitely many surfaces obtained by blowing up products of curves with the projective line also detects all characteristic-primary torsion in $\mathrm{CH}^2(X)$. This gives one part of the proof of principality. A separate filtration argument treats the possible connected kernel with connected dual.

Section 6 proves structure-sheaf vanishing, Hodge-to-de Rham degeneration, the Hodge–Witt property and formulas for the Hodge numbers in dimension three. The structure-sheaf argument adapts Nygaard's 1978 proof for separably unirational threefolds. The statements do not imply torsion-free integral crystalline cohomology or the existence of a universal codimension-two cycle.

## Checks and limitations

Run `python3 check_free.py` with Python 3.9 or later and `latexmk -pdf free.tex` to rebuild. The script checks 135 systems of node equations in dimensions three through eight and 1,680 finite models of the filtration quotient, including nonalternating pairings in characteristic two. It checks linear algebra only. The geometry is a written argument. This draft has had internal AI-assisted review. There is no claim of external peer review or priority.
