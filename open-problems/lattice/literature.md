# Fixed-scale lattice dimension and related questions

This note records the state of the search on 27 December 2026 UTC. The manuscript is a research draft. No priority claim is implied by these searches.

## The question and which parts are addressed

[Dranishnikov and Sapir, *On the dimension growth of groups*, arXiv:1008.3868v4](https://arxiv.org/abs/1008.3868v4) is the source. See Definitions 1.1–1.4 and Question 3.9 on page 10. Our chain condition includes steps at distance exactly equal to the scale. The dimension is one less than the number of colors. See also their [journal article](https://doi.org/10.1016/j.jalgebra.2011.09.004) and [corrigendum](https://doi.org/10.1016/j.jalgebra.2012.07.048).

The paper gives a negative answer to two subquestions. Equality with the rank fails starting at rank four. Every positive power lower bound fails, including at any larger fixed scale. Uniform boundedness at scale two remains an open issue in this work. The estimates also rule out a potential approach explained in Remark 5.7 of Dranishnikov and Sapir to exponential ordinary dimension growth in Thompson's group \(F\). We draw no conclusion about the growth of \(F\) itself. Recent motivation for ordinary dimension growth can be found in [Grebík, Marks, Rozhoň and Shinko, arXiv:2608.22565](https://arxiv.org/abs/2608.22565).

## Nearby coloring problems

* The discussion at [MathOverflow 37449](https://mathoverflow.net/questions/37449/) concerns a coloring in infinite rank. Uniform component diameters over all ranks would be an extra requirement. Our periodic constructions have diameter bounds depending on the rank.
* [Esperet and Wood, arXiv:2205.04953](https://arxiv.org/abs/2205.04953), and [Campbell et al., arXiv:2407.21360](https://arxiv.org/abs/2407.21360), study colorings of graph products. The distinction between the strong product of many paths and a fixed power of their Cartesian product matters here. In the strong product it is possible to change every coordinate in one step.
* A related selection problem arises from [Mirzakhani and Vondrák, arXiv:1611.08339](https://arxiv.org/abs/1611.08339), on Sperner colorings. [Papaz and Jojić, arXiv:2511.03036v2](https://arxiv.org/abs/2511.03036v2), Theorem 1, give a two-label bound for simplex-lattice hyperedges obtained by adding a unit in all possible positions. Section 6 explains why that one-sided bound on the number of labels does not directly separate changes in a selected gap along the chains here. Other related counts include [Jojić and Papaz, arXiv:2506.07201](https://arxiv.org/abs/2506.07201), and [Calvo et al., arXiv:2506.05581](https://arxiv.org/abs/2506.05581). These count simplices subject to label conditions.

## Search coverage and limitations

Searches used arXiv, Crossref, MathOverflow, citation searches for the source problem and related work, Hexagon, DataCite, GitHub and the [Kiwi collection](https://github.com/aadrianvv/kiwi-math-slopdrop) ranked index. Combinations included “dimension growth”, “asymptotic dimension”, “integer lattice”, “clustered coloring”, “clustered colouring”, “graph products”, “Sperner”, “simplex lattice”, “lamplighter”, “Dranishnikov” and “Sapir”. Hexagon terms were also queried individually, including Dranishnikov, Sapir, lamplighter, wreath, clustered, asdim and Sperner. The Kiwi Sperner entry and the Hexagon Sperner entries found concern other problems. The direct Zenodo API returned HTTP 403, so Zenodo was checked through DataCite with record prefix 10.5281. Some indexes rate-limit queries or have gaps, especially for recent and unindexed materials. The search covered preprints available through December 2026.

We have not located an earlier proof of the polylogarithmic bounds or the scale-two rank-four value. Results phrased using other terminology, or implicit in more general constructions, are especially hard to exclude. An independent literature review remains desirable.
