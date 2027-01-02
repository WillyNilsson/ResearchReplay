# Resolving corank-two fibers of a generic projection

Willy Nilsson, with substantial AI assistance from ChatGPT and Codex. Research draft, January 2027. No priority claim.

[Paper](corank.pdf) · [LaTeX source](corank.tex) · [Finite checks](check_corank.py)

For $c\ge2$ and $2c+4\le d<3c+4$ a smooth projective $d$-fold over an infinite field admits a sequence of smooth blow-ups and blow-downs ending with a closed subvariety of codimension $c$ in a smooth iterated blow-up of projective space. All target centers have dimension less than $d$.

The proof continues the projection construction of [Curvilinear projections and coefficients of algebraic cobordism](../cobordism/). A general high-degree projection can now have fibers with local algebra $k[x,y]/(x,y)^2$. Blowing up the maximum length locus yields a singular source. We identify the transverse singularity with the cone over $\mathrm{Gr}(2,5)$, resolve it, and give two explicit smooth blow-up sequences to a common model. The projection calculations include characteristic two.

## Consequences

- For the additive group of marked smooth cycles in [the companion paper](../cobordism/) over any field,
$$
0<d<3c+4,\quad c\ge2\quad\Longrightarrow\quad (c-1)!\, A_d(k)=0.
$$
This gives integral vanishing through dimension nine, and vanishing after localization at $\ell$ through dimension $3\ell+3$.
- The coefficient comparisons there extend to the same ranges. The derived comparison with Annala’s theory retains the inversion of the characteristic exponent.
- The middle Witt and determinant formulas in [Middle discriminants of surfaces and fourfolds in positive characteristic](../discriminants/) and the rational quadratic space on the generalized Tate part extend to eightfolds.

At $d=3c+4$ the jet estimates allow additional support points and higher local length. The argument here deals only with the earlier range.

## Verification

Run the following with a standard LaTeX installation and Python 3.9 or later.

```sh
latexmk -pdf -latexoption=-no-shell-escape corank.tex
python3 -B check_corank.py
```

The script checks 127,141 projections of rational points and 722 rank-three algebras over the fields of orders 2, 3 and 5. It tests the Plücker equations, split and ramified double fibers and the size of the quadric locus. These finite checks serve as consistency tests.
