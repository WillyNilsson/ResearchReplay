# Many unitary Lamé equations on one explicit torus

[PDF](Unitary.pdf) · [LaTeX source](Unitary.tex)

Chou, Wang and Wu ask how many distinct accessory parameters on a *single* elliptic curve can yield unitary monodromy for the integral Lamé equation. This draft proposes the lower inequality in [Conjecture 1.4](https://arxiv.org/abs/2612.42250v1) for every degree. For each integer $n\ge2$ take

$$
 \tau_n=\frac12+\frac{i}{\pi}\log\frac{200 n(n+1)}{163}.
$$

The claimed count there is **at least** $1+\lceil n/2\rceil$. For degrees 2 through 31 the direct certificate gives equality on this torus. This does not give the conjectured upper bound over all tori.

## Where the count comes from

The two recent sources are [Chen and Lin](https://arxiv.org/abs/2610.07830v1), especially (3.11) and (4.15), and [Chou, Wang and Wu](https://arxiv.org/abs/2612.42250v1), especially Lemmas 2.1 to 2.3 and Section 6. The proof uses their local monodromy and strict sign results.

Sections 2 to 4 of this draft use a degree on the spectral curve, a cusp integration constant and an estimate for a Fredholm determinant. This combination controls the sum of vertical slopes in each high pair without computing the individual slopes. Sections 5 to 7 certify the remaining three scalar integrals, uniformly in the degree. Section 8 gives a separate check in low degrees.

## Running the certificates

Use Python 3 with assertions enabled in this directory.

- `python3 check_low.py` uses the standard library and prints [three interval bounds](check_low.txt). Its name refers to the low spectral modes of the uniform argument for degrees at least 32.
- `python3 check_small.py` imports the ball operations from the first file. It uses mpmath to suggest centers and checks each by integer bounds before counting signs. See the [complete transcript](check_small.txt).

The proofs include analytic error estimates needed to use the computed intervals. This is an AI-assisted research draft for independent mathematical review.
