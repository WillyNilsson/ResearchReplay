# Sharp bounds for products in perverse filtrations

**Willy Nilsson** · Research draft developed with substantial AI assistance

[Paper](products.pdf) · [LaTeX](products.tex) · [Finite checks](check_products.py) · [Earlier counterexamples](../multiplicativity/)

For a proper flat map of smooth complex varieties, define the loss to be the smallest $e\ge0$ for which products from filtration steps $i,j$ always lie in step $i+j+e$. Thus zero means multiplicativity. Put $b=\dim X$ for the base and $u=\lfloor r/2\rfloor$ for relative dimension $r$.

| Question | Proposed exact maximum |
| --- | --- |
| With no further assumption, globally, locally or in the derived category | $\min(b,u)$ |
| On the fibers when the global filtration is multiplicative | $\max(0,\min(b-1,u))$ |
| Globally when all fiber filtrations are multiplicative | $\max(0,\min(b-2,u-1))$ |

Theorem 1 also classifies every possible pair of global and local losses at fixed dimensions. The examples can be taken projective with connected fibers. The [subsequent paper](../three-losses/) treats all triples that also specify the derived loss.

**Algebraic cycles can behave differently.** Theorem 2 gives a family over projective $c$-space in relative dimension $2c$ where all three cohomological losses vanish. The loss is $c-1$ on rational Chow groups for every motivic perverse filtration lifting the truncations. The construction uses a degree-zero line bundle of infinite order on an elliptic curve. The paper also gives an integral relative Chow decomposition of a family of graph closures, and a formula transferring the effect of a divisor to the three cohomological tests.

These results concern general maps. They make no claim to resolve the conjectures specific to Hitchin systems. The quantitative cohomology bounds use classical inputs. The Chow comparison uses the [relative Chow paper](../relative/) and the [surface criterion](../multiplicativity/) in the indicated ranges. No priority claim is made. Literature searches and AI-assisted reviews are incomplete. This draft has no external peer review.

Run `python3 check_products.py` with Python 3. It tests reciprocal and fiber polynomials through matrix size 64, 26,295 directions in finite fields, 12,922 feasible dimension and loss pairs, 330,044 index triples with positive gap and 14,868 column index bounds. The tests do not verify the geometry, sheaf arguments or rational equivalences.
