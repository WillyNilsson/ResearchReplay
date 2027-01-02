# Local coefficients of derived algebraic cobordism

**Willy Nilsson** · Research draft with substantial AI assistance from ChatGPT and Codex · January 2027

[Read the paper](Local.pdf) · [LaTeX source](Local.tex) · [Research index](../README.md)

The problem is Conjecture 1.1 in Annala's [Algebraic Spivak’s theorem and applications](https://doi.org/10.2140/gt.2023.27.351). Does the Lazard ring give all coefficients of geometric derived algebraic cobordism over a local Noetherian ring?

## Two arguments, with different inputs

* **Theorem 1** works one degree at a time. After inverting the characteristic exponent, a comparison for finitely generated fields gives the comparison in that degree for equicharacteristic regular local rings. This uses [Panin, Theorem 5.1](https://arxiv.org/abs/1707.01756v1), spreading of representatives and relations, and Popescu’s theorem. Applied to Annala’s own field result it gives degrees 0, −1 and −2. Applied to [the cyclic-cover draft, Theorem 2](https://github.com/WillyNilsson/ResearchReplay/blob/467934c8b8f20a03004e2a8a809e4b18b7411768/research-notes/realization-and-rigidity/cyclic/cyclic.pdf) it gives all degrees.
* **Theorem 3** gives a conditional integral comparison in positive characteristic and a smooth presentation of Chow groups. It uses three stated hypotheses on projective resolutions and factorization over the prime field. See the [December 2026 overview](https://www.math.ias.edu/~bhatt/resolutions/overview-2026-12-07.pdf), pp. 17 and 20–21. This draft has not checked the accompanying Lean declarations. The first argument is independent of those hypotheses.

Both arguments extend to connected regular semilocal rings. General singular local rings and mixed characteristic are outside these results. The paper concerns Annala’s geometric theory. The comparison for the diagonal of the motivic spectrum MGL is a separate question.

## Verification

Checks here are mathematical. The proof spells out the cotangent-amplitude issue in spreading a decomposition relation, the fibers at 0 and 1 of the finite correspondence, and the degree of the unchanged fiber in the conditional resolution argument. The LaTeX builds with pdfLaTeX. No external review or formal verification is claimed.
