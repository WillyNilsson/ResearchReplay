# Three ways to detect a product in a perverse filtration

**Willy Nilsson** · Research draft developed with substantial AI assistance

[Paper](triples.pdf) · [LaTeX](triples.tex) · [Finite checks](check_triples.py) · [Sharp bounds](../product-loss/) · [Earlier counterexamples](../multiplicativity/)

A cup product can preserve the filtration on the total space and on every fiber while missing its required truncation in the derived category by **any number of steps**. This persists even if the base is simply connected. The family has abelian general fiber.

Theorem 1 proposes the complete list of triples for a proper flat surjection of smooth connected complex varieties. Write $b$ for base dimension and $r$ for relative dimension. A loss is the smallest nonnegative shift permitting all products of grades $i,j$ to land in filtration step $i+j+\text{shift}$. The three tests are global cohomology ($g$), cohomology of every fiber ($s$), and multiplication of perverse truncations in the derived category ($n$).

* $0\le g,s\le n\le\min(b,\lfloor r/2\rfloor)$.
* If $n>g$ then $b\ge n+1$.
* If $n>s$ then $b\ge n+2$ and $r\ge 2n+2$.

Every allowed triple has smooth projective examples with connected fibers. One construction has simply connected base and allows multiple fibers. A second has reduced fibers and the global loss becomes $n$ on a connected finite étale cover. These are separate assertions. The first example with $(g,s,n)=(0,0,1)$ has base dimension three and relative dimension four.

The construction uses a family of degenerating abelian surfaces with level three. A normal bundle of degree zero on each elliptic fiber has a nonzero mixed Chern class on the family. Finite group actions control which of the three tests can see it. The draft uses classical complex geometry and the decomposition theorem. It makes no claim specific to Hitchin fibrations. It has had AI-assisted internal checks and has no external peer review. No priority claim is made.

Run `python3 check_triples.py` with the Python standard library. The script checks the pencil action and 18 faces, a group of 51,840 matrices and its orbit of 80 nonzero characters, 201 toric cones, 4,389 inertia pairs and 139,441 admissible dimension and loss tuples through $b=18$, $r=36$. These finite calculations do not verify the geometry, sheaf arguments or theorem.
