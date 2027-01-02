# How many spectral points does a network cost?

[Research draft PDF](Diamonds.pdf) · [LaTeX source](Diamonds.tex)

On the depth $k$ binary diamond the demand value of an optimal single point is $\sqrt{k+1}$. The unrestricted value is $k+1$, and exactly $2^k$ points are needed to attain it. The draft determines the support scale for every fixed fraction, including the square-root prefactor, and describes the repeated transitions just below full value.

Theorem 2 gives the finite reduction to predictable vector sums. It applies to recursive even cycles with paired edge weights and antipodal demands. Reshetnyak majorization bounds arbitrary CAT(0) components and a conditional-expectation construction attains the game in planes. The limiting function for general path weights is a Shannon rate-distortion curve. This supplies examples for [Xu's support question, Section 7.3(1a)](https://github.com/SofiaXu/beyond-cut-bounds/blob/1efcbd13397abcb662b2092a05e1cd0e713a1a0c/paper/sections/07-open-problems.tex).

## Checks and boundaries

Run `python3 diamonds.py` and `python3 critical.py` here with assertions enabled. Both use the standard library. See [the reconstruction and finite games](diamonds.txt) and [the critical regime](critical.txt). The proof of the limiting law is in the text. The exact leading constant for fixed support above one remains open in this draft.

Section 1 links the pinned spectral inputs and explains the role of the earlier diamond obstruction and entropy arguments. This AI-assisted draft has not had external peer review.
