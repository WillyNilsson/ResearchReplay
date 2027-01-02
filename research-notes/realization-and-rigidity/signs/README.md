# Which permutation groups occur in the inverse Floquet problem?

**Willy Nilsson** · Research draft with substantial AI assistance from ChatGPT and Codex · January 2027

[Manuscript](Signs.pdf) · [LaTeX](Signs.tex) · [Exact finite checks](check_signs.py) · [Recorded output](check_signs.txt)

The variable followed around closed loops is the complex logarithm of a Floquet multiplier. The period is marked in advance. Even when translates of the logarithm identify branches, the closed-loop permutation group can have several orbits and unexpected relations between their signs.

- Theorems 1 and 2 classify the possible groups for complex and real continuous potentials. Each group in the classification has an example analytic in a strip.
- Theorem 3 gives the minimum spectral genus for each complex group. Sections 4–5 construct a surface by identifying pairs of slits, move its critical multipliers, and use the classical Baker–Akhiezer function to obtain an actual periodic potential.
- Theorem 5 reads off the real group from coincidences of heights in the quasimomentum plane. It allows infinitely many open gaps. Lemma 6 supplies local analytic examples by a weighted Fourier inverse argument.
- Theorem 7 gives the sharp maximum of the minimum genus for a fixed number of orbits, with all equality cases. In particular with three orbits one can force all three signs to agree, and this needs genus three. That sign rule cannot come from a real potential.

The proof uses the [companion sign rule and group lemma](https://github.com/WillyNilsson/ResearchReplay/blob/2d5f259fa2641f3af3d780a83970d8357b6832e6/research-notes/realization-and-rigidity/continuation/Inverse.pdf) and classical one-dimensional Floquet theory. The question is finer than irreducibility modulo translations as in [Liu, Theorem 1.1](https://arxiv.org/abs/2609.16763v1). The manuscript identifies its classical inputs and contains the details of the inverse construction.

Run `pdflatex -no-shell-escape Signs.tex` twice, then `python3 -B check_signs.py` using Python 3.10 or later. Two enumerations agree through 14 orbits. The checks include the equality statement for the maximum and 3,584 parity patterns for a single height. They cover finite combinatorics only.

Proposed arguments for review. No priority claim or formal verification.
