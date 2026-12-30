# Finite mass coordinates for the Thurston compactification

Willy Nilsson · Research draft with substantial AI assistance · 30 December 2026

[Paper](mass.pdf) · [LaTeX](mass.tex) · [Sample calculations](check_mass.py)

For numerical signature $(2,n)$ the proposed compactification of supported stability conditions modulo $\mathbb C$ is a closed $(2n+2)$-ball. Its interior parametrizes stability conditions, and the reduced locus closes to an equatorial $2n$-ball. This works using all objects and also using one finite list simultaneously for every single positive weight. In the indefinite case the locally finite components that fail support map to a dense set of measure zero on the boundary. Each closes to a disc there.

The concrete examples are twisted or untwisted projective abelian surfaces, twisted projective K3 surfaces without spherical objects, and cubic fourfold and even Gushel–Mukai fourfold or sixfold categories without spherical objects. The framework depends on the [surface](../stability/) and [K3-category](../calabi-yau/) drafts. In particular it uses the positive frame description and the existence of stable representatives. The unrestricted projective K3 case with spherical objects remains outside these arguments.

The paper treats the embedding and ball predictions of [Bapat–Deopurkar–Licata](https://arxiv.org/abs/2011.07908v2) and the related questions in [Kikuta–Koseki–Ouchi](https://arxiv.org/abs/2211.08001v1), Question 3.7, in these examples. Section 6 proves an obstruction to symmetric intersection functions and gives an asymmetric construction with two rows of Euler pairings. [Polishchuk](https://arxiv.org/abs/2612.02775v2) already obtained the unweighted Picard-one abelian compactification and introduced the projected mass approach used here.

## Counts and checks

For rationally isotropic lattices, seven tests suffice for $n=1$ and thirteen for $n=2$. Section 4 gives explicit quadratic-size lists, as well as a nonconstructive $4n+7$ bound for $n\ge1$ independent of arithmetic. No minimality is claimed.

Run `python3 check_mass.py` with Python 3.10 or later. The script constructs example conic lists of sizes 7, 13, 20 and 28 and two anisotropic lists of sizes 9 and 16. It computes ranks modulo a prime, checks the quadratic constraints exactly and compares 155 floating-point weighted integrals with the phase formula, recording four zero sites separately. These are sample checks. They do not prove injectivity for all weights or verify the categorical inputs. Rebuild with `latexmk -pdf mass.tex`.

No priority claim. The literature search is incomplete. AI-assisted review is fallible. There has been no external peer review or formal verification.
