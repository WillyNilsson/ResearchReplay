# Cyclic interpolation and local coefficients of derived algebraic cobordism

**Willy Nilsson** · Research draft with substantial AI assistance from ChatGPT and Codex · January 2027

[Paper](Interpolation.pdf) · [LaTeX source](Interpolation.tex) · [Research index](../README.md)

## Question and status

[Annala, *Algebraic Spivak’s theorem and applications*, Conjecture 1.1, p. 353](https://doi.org/10.2140/gt.2023.27.351) asks whether geometric derived algebraic cobordism of a Noetherian local ring is the Lazard ring. This draft and [Smooth generation by derived blow-ups](https://github.com/WillyNilsson/ResearchReplay/blob/6c3fc5e0748c7d89b4ff5d626d37950613d9f4fb/research-notes/realization-and-rigidity/derived/derived.pdf) propose an integral proof, including mixed characteristic, for both universal precobordism and cobordism. The formulation allows a connected nonempty semilocal spectrum. The problem for the motivic spectrum MGL is separate.

This is a research claim for scrutiny. Neither argument has been independently peer reviewed or formally verified. No claim of priority.

## How to read the proof

* **Theorem 1** combines the companion paper's Theorem 1 with the divisibility and annihilation calculations of Theorem 2 here. Smooth generation is essential to iterate divisibility in the entire additive quotient.
* **Section 2** bounds the exponent in relative dimension $d$ by $d!$. This is an integral Koszul calculation on a deformation of a smooth pair over a possibly singular ring.
* **Section 3** evaluates the contribution of the fixed locus on a modified quotient. The modification uses weight inequalities on monomials, avoiding normalization over a nonreduced base. A power of the prime is canceled only in the computation of ordinary intersection numbers.
* **Sections 4–5** join cyclically ordered tuples to jets using one finite flat group over $uv=\zeta_\ell-1$. Its translation quotient has a scaling action whose boundary stabilizers have order prime to $\ell$.
* **Section 6** takes a derived intersection in an auxiliary projective space to miss all nonfree orbits. This gives the divisibility identity for every prime.

## Related arguments

The previous [local comparison](../local/) is independent of interpolation and has two more restricted routes. This argument uses no resolution announcement. It also avoids resolving the cover in the earlier [cyclic](../cyclic/) and [jet](../jets/) calculations. The bivariant operations are used on schemes projective or quasiprojective over Noetherian rings in [Annala's conventions](https://arxiv.org/abs/1911.12493v2).

## Finite checks

The [group and norm test](check_interpolation.py) uses a cyclotomic ring with nilpotents at 2, 3 and 5. [Recorded output](check_interpolation.txt).

The [monomial test](check_multiplicities.py) counts upstairs and downstairs lengths separately in nine cases. For the fifth roots and relative dimension two the two top differences are 156 and 12,187,500. Their ratio is $5^7$. [Recorded output](check_multiplicities.txt).

Both scripts use standard Python 3.9 or later. These finite computations do not check the general geometry or the generation theorem.

```sh
pdflatex -no-shell-escape Interpolation.tex
pdflatex -no-shell-escape Interpolation.tex
python3 -B check_interpolation.py
python3 -B check_multiplicities.py
```
