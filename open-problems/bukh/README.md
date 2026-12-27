# Avoiding labelled trees at one scale and at several scales

Prepared for Willy Nilsson with AI assistance. We make no claim of priority. Literature searches are incomplete.

[Read the paper](trees.pdf) · [Standalone TeX](trees.tex) · [Sources and proof review](review.md)

The starting point is [Boris Bukh, Measurable sets with excluded distances](https://arxiv.org/abs/math/0703856v2), Section 7, page 20. In dimension at least two each edge of a graph may carry its own admissible symmetric probability measure. A copy places the edge differences in the specified supports. Its vertices may coincide when the edge constraints permit it. The quantity m is the supremum of centered upper cube densities of measurable sets avoiding the graph.

## Results

- **Theorem 1** verifies all seven of Bukh's supersaturability conditions for tree avoidance. Among connected finite simple graphs with at least one edge, the trees are exactly those with this property for every admissible labeling. On a cycle, a suitable assignment of ordinary Euclidean lengths gives an obstruction.
- **Theorems 2 and 3** determine the limiting density when two rooted trees are joined at the root and the second is dilated. The answer is a weighted optimization on the large tree. Bukh's suggested maximum of the two separate densities fails in general. For a fixed ordered pair of nontrivial rooted trees it holds for every admissible labeling exactly when the dilated tree is an edge. Section 2 gives explicit slab examples with smooth edge densities covering both root positions on a two-edge path.
- **Theorem 4** handles an independent, strictly separated scale for each edge. Delete the largest edge to obtain two trees. If their limiting densities are a and b and the deleted edge alone has avoidance density c, the new value is max{a, b, c + (1−c)ab}. The initial value for a single vertex is zero. For simultaneous avoidance of a list of trees with one strict order on all edges, multiply the individual limits.
- **Section 6** also gives an ordinary Euclidean counterexample to the proposed maximum. If ρ is the avoidance density for distance one, take a unit edge and join its root to the endpoint of a path with consecutive lengths R,1. Dilate that path by t. Sending t to infinity and then R to infinity gives ρ + (1−ρ)ρ², strictly above ρ. A sufficiently large fixed R works. The argument does not give a numerical threshold.
- **Section 7** extends the smoothing argument to certain Euclidean distance graphs with dense locally independent realizations and maximum degree below the dimension. The cycle obstruction in Theorem 1 uses a particular degenerate labeling.

The isolated one-vertex tree is treated separately. Its avoidance property forces the empty set and fails Bukh's positivity condition. A one-vertex piece is also needed for the recursion.

## Reproduce the checks

Use pdfLaTeX with the usual AMS, Latin Modern and formatting packages. The optional rational checks use the Python 3 standard library with assertions enabled.

~~~
pdflatex -halt-on-error trees.tex
pdflatex -halt-on-error trees.tex
pdflatex -halt-on-error trees.tex
python3 check.py
~~~

Compare [check.txt](check.txt). The script enumerates root positions and triples in the two slab examples and verifies the rational bounds 12201/20000 and 17101/30000. The general theorems use the written proofs. This draft has not undergone independent journal review or formal verification.
