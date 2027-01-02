# Smooth generation by derived blow-ups

Willy Nilsson, with substantial AI assistance from ChatGPT and Codex. Research draft, January 2027. No priority claim.

[Paper](derived.pdf) · [LaTeX source](derived.tex) · [Finite checks](check_derived.py) · [Transcript](check_derived.txt)

For a smooth projective scheme $X$ over a Noetherian semilocal ring $A$, this draft proposes an integral proof that projective maps $V\to X$ with $V$ smooth over $A$ generate both universal precobordism and algebraic cobordism. For $A$ a field it allows any smooth quasiprojective $X$.

The proof of generation in Theorem 1 is independent of the companion drafts. It also gives vanishing in degrees above the relative dimension and yields Corollary 7 on the degree-zero ring of a connected semilocal base.

For the field case, Corollary 2 combines generation with the additive coefficient computation from [Jet spaces and integral coefficients of smooth cobordism](../jets/) and [Curvilinear projections and coefficients of algebraic cobordism](../cobordism/). This gives a proposed proof of the Lazard coefficient isomorphism over every field for both derived theories. The full coefficient assertion for general local rings needs a further argument.

## Construction

Consider a projective quasismooth cycle embedded over $X$ in a projective space bundle with virtual codimension $c>0$. On its derived blow-up $Y$ along the cycle, let $E$ be the exceptional divisor. The key class is

$$
                    c_1(\mathcal O_Y(E))^c.
$$

Expanding its line bundle as a difference of two very ample line bundles expresses the class through at least $c$ cuts. The exceptional fibers have dimension $c-1$ even above points of derived excess. Thus general cuts decrease the dimension of the nonsmooth locus on closed fibers.

Taking one copy of the exceptional divisor itself gives a second calculation. Projective bundle integration recovers the original cycle with coefficient $(-1)^{c-1}$, up to positive Chern markings. Those markings permit a separate decrease of the same dimension by cutting on flag bundles. This calculation uses the [Khan–Rydh derived blow-up](https://arxiv.org/abs/1802.05702v2) and [Annala's Chern classes](https://arxiv.org/abs/1911.12493v2).

## Verification

Run the following with a standard LaTeX installation and Python 3.9 or later.

```sh
latexmk -pdf -latexoption=-no-shell-escape derived.tex
python3 -B check_derived.py
```

The script checks 5,478 Jacobians and 74,695 exceptional directions over five small matrix spaces. It also compares 720 projective bundle integrations in changes of orientation of the Chow ring, using both the embedding formula of Lemma 4 and interpolation. In 393 cases at or above the top relative power the positive Chern corrections are nonzero. These are finite consistency checks only.
