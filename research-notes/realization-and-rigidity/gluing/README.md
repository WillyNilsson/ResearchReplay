# Finite spines, treewidth two and a six-site separation

**Willy Nilsson** · Research drafts with substantial AI assistance from ChatGPT and Codex · January 2027

## [Gluing spectral spaces along convex subsets of Euclidean flats](Gluing.pdf)

A spectral wire table assigns a distance to each pair of sites using the value of one tensor spectral point on the pair's binary wire. Theorem 1 proposes that Euclidean pieces glued along arbitrary nonempty closed convex sets in a tree always carry compatible spectral prices. In particular a finite segment can serve as the common spine of many planes. The proof uses a conditional equality of prices, an infinitesimal mean-width comparison and a reflection argument.

Sections 6 and 7 apply this to a connected supply graph of treewidth at most two. Fix lengths on the edges of a completion to a 2-tree. Gluing comparison triangles then maximizes all demand distances simultaneously. This gives a field-independent criterion for asymptotic exact graph tensor conversion. A semidefinite program with blocks of order at most three computes the best certificate using **one** spectral point. The full feasibility test may require several points.

[LaTeX](Gluing.tex) · [Finite checks](gluing.py) · [Run record](gluing.txt)

## [Six sites separate a finite spine from Hilbert products of trees](Trees.pdf)

Theorem 1 gives an explicit linear inequality on ordinary distances. Every Euclidean product of real trees obeys it, including products with infinitely many factors. Every positive sum or limit of these distance tables obeys it as well. Four planes glued along a segment violate it. This metric proof is independent of the spectral results.

The supply graph is $K_{2,4}$. Among the four tips there is a triangle and one pendant edge. A fifth edge closes a second cycle. Its shortest path on the finite spine has to use an endpoint. This is the only requested tip route whose straight crossing would miss the segment. Combined with the gluing theorem, the placement gives a single spectral obstruction over any field. Six is minimal **if** the [earlier five-point cone theorem](https://github.com/WillyNilsson/ResearchReplay/blob/75d0d936d6d9ecf646c8dc6e027d3bb940a360af/gln-research/applications/book-cone/BookCone.tex#L44-L46) holds.

[LaTeX](Trees.tex) · [Finite checks](check_trees.py) · [Run record](check_trees.txt)

## Dependencies and reproduction

OpenAI's [Euclidean geometry preprint](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) and Lean files provide spectral doubling, curvature, limits and flat prices. In particular see [doubling_of_placements](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/SpectralBooks/BookPlacement.lean#L45-L63) and [flatDiagonalLaw_chart](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean#L100-L111). The finite attachment argument comes from [ClareLab R0025](https://github.com/clareLab/math/blob/1396342ca3ac68fd14b48bd8289a7733d0120c5bbbfe5033bebf91ed84e5d161/README.md#L1655-L1656). See also the [Euclidean sheet construction](https://github.com/roymend/math/blob/077bab862f0700f3ce12a69fe5b1c58ffcfa7a3b/tensor-geometry/papers/Sheets.tex) and [Xu's network rate theorem](https://github.com/SofiaXu/beyond-cut-bounds/blob/1efcbd13397abcb662b2092a05e1cd0e713a1a0c/paper/sections/02-framework.tex). The gluing draft details what is taken from each source.

Compile each LaTeX source twice with pdfLaTeX. Run `python3 -B gluing.py` and `python3 -B check_trees.py`. The scripts use standard Python 3.10+ modules. The checks include exact primal and dual comparisons on 285 paths, collapsed seams, rational bounds for the six-site violation and 31,410 one-coordinate tree cases. They cannot establish existence of spectral points or the universal metric estimates.

Proposed proofs for review. No priority claim, external peer review or formal verification.
