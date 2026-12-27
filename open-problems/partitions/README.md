# Circular partitions of polygons and the tangent indisk conjecture

Prepared for Willy Nilsson with AI assistance. We make no claim of priority. Literature searches are incomplete.

[Read the paper](round.pdf) · [Standalone TeX with figures](round.tex) · [Statement and literature review](literature.md)

The cost of a closed convex polygon is its smallest enclosing radius divided by its largest inscribed radius. A partition must cover every point, including the boundary, with disjoint piece interiors. Its cost is the supremum of the piece costs.

**The unrestricted finite square problem has a prior solution by [Kish](https://hexagonmath.org/abs/2612.06099v1).** The equilateral triangle case is due to [Damian and O’Rourke](https://arxiv.org/abs/cs/0304023v2). The present construction uses a hexagonal cap with six 300° cone points. Section 1.2 compares the two square constructions.

## Results

- **Theorem 1** gives the finite infimum for every triangle and every convex quadrilateral in terms of its smallest angle α. It is never attained. The formula also holds for every convex polygon with α at most 76.34541525…°, and in the limit of vanishing maximum piece diameter for α at most 90°.
- **Theorem 2** keeps the finite rectangle infimum at 1.28868446187… even when consecutive pieces along each side must have mutually tangent largest inscribed disks. A corner piece uses the same disk for both sides. For a square this disproves the proposed lower bound 1.28939 in Conjecture 1 of Damian and O’Rourke, Section 5.4. The extra pieces inserted near the common tangents stay off the square boundary.
- **Section 6** treats countable partitions separately. On triangles and convex quadrilaterals the infimum is the larger of 5/4 and (1 + csc(α/2))/2. A partition attains it precisely when α exceeds 2 arcsin(2/3). In particular rectangles have minimum 5/4. Theorem 7 also gives a locally finite tiling of every simply connected open plane region by convex polygons of cost strictly below 6/5.
- The full extension to arbitrary polygons remains outside the scope of the paper. The proof gives existence and does not specify a practical number of pieces at a prescribed tolerance.

## Reproduce the checks

Use pdfLaTeX with AMS, Palatino, TikZ and standard formatting packages. For the main verification use Python 3.8 or later with only its standard library. Keep the two integer tables [moved.tbl](moved.tbl) and [disks.tbl](disks.tbl) next to [check.py](check.py).

~~~
pdflatex -halt-on-error round.tex
pdflatex -halt-on-error round.tex
pdflatex -halt-on-error round.tex
python3 check.py
~~~

Compare [verified.txt](verified.txt). The script uses rational arithmetic and outward-rounded integer intervals. It checks the elementary boundary inequalities, six tail estimates, 42 powered faces with 244 oriented edges and 1,780 parameter intervals for the common-tangent construction. Section 7 explains the reduction to these finite tests.

An optional cross-check uses Python 3 with mpmath and assertions enabled.

~~~
python3 audit.py
~~~

The [second script](audit.py) reads the TeX tables, compares the data files, recomputes the 42 powered faces via complex powers at 75-digit precision and samples both sets of boundary equations. See [audit.txt](audit.txt). These numerical samples supplement the interval certificates. The analytic estimates, topology, conformal mapping and gluing arguments rely on the written proofs. This draft has not undergone independent journal review or formal verification.
