# Cassels–Tate pairings on common Selmer classes of quadratic twists

[Paper](signs.pdf) · [LaTeX](signs.tex) · [Checks](check_signs.py)

Research draft by Willy Nilsson with substantial AI assistance. No priority claim, external peer review or formal verification. The results depend on the weighted tail and localization theorems of the [number-field draft](../selmer-number-fields/).

## The question

Fix quadratic twists of an elliptic curve over a number field. Their two-torsion modules are canonically the same. Take two independent classes belonging to every two-Selmer group in the list. Each curve gives a pairing value of zero or one on this ordered pair. How are these values related?

In the naive height limit each admissible pair on each curve contributes one observation. For the original curve and one nontrivial twist, Theorem 1 gives four equally frequent patterns. For an arbitrary list including the original curve, the vector is uniform subject to local equations from the affine relations between the characters. For example, the list 0, α, β, α+β for two independent characters gives eight equally frequent patterns when the local data are held fixed.

**Sampling matters.** A curve with a common subgroup of size a contributes (a−1)(a−2) observations. The statement concerns this sample of marked curves.

## Arguments to inspect

- Theorem 2 counts lifts to four-torsion with any prescribed finite list of local classes. The sum of the local theta obstructions must vanish. The proof includes inner forms with local obstructions of order four.
- Section 3 converts the count into a signed sum by global duality. After Fourier inversion the dependent pairs account for the entire signed mean.
- Section 4 gives a second route to Theorem 1 using only the lower count, the ordinary average seven of [Bhargava and Shankar](https://arxiv.org/abs/1312.7333) or [Bhargava, Shankar and Wang](https://arxiv.org/abs/2604.16978), and positivity of a finite transform. The two routes share part of their proof.

Run `python3 check_signs.py` with Python 3.10 or later. This checks the nine extreme rays of the cusp estimate, the normalization of the determinant quartic on 2,401 inputs, 350 affine character identities and 195,508 finite transform cases. The script does not check the global descent or asymptotic estimates. Build with `latexmk -pdf signs.tex`.
