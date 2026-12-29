# 1 · Bourgain and transport in the plane

**Decision.** Leave the question open. We found two tests with an explicit scale that would suffice to disprove universality. We do not have the estimates they require.

Bourgain asks whether a common finite distortion suffices to embed every finite metric space in the planar first Wasserstein space. By [Andoni, Naor and Neiman §1.5](https://arxiv.org/abs/1509.08677) and [Naor](https://arxiv.org/abs/1809.02376), this amounts to asking if the planar transportation cost space fails every finite Rademacher cotype inequality. This property survives changing Euclidean distance to Manhattan distance. By Maurey–Pisier, a positive answer would supply arbitrarily accurate linear copies of each finite sup space, even with charges on finite square grids. Conversely those copies would suffice, using finite distance coordinates and adding the same positive measure to the finitely many image charges before normalizing.

## The most useful tests

1. [Planar graph test](planar.md). A positive answer forces simultaneous primal and dual increments in prescribed finite sets with an arbitrarily small fraction of disagreements. The angle count forces at least one disagreement and charges high-order junctions against them. A uniform positive fraction for even one admissible choice of signs would prove a negative answer. Counting corners alone does not give it. In another formulation a positive answer forces uniformly complemented Euclidean sections of arbitrary dimension in spaces of scalar bounded variation on planar graphs.
2. [Square grid test](omega.md). A positive answer forces a logarithmic loss for tensor decompositions of vector functions of bounded variation. A sublogarithmic upper bound would exclude it. The analogous estimate for arbitrary planar graphs in the first note has a different threshold.

## Limits of the approaches tried

[Repetitions of coordinates](face.md) force near purity of paths for one cube face at a time. The separate decompositions need not agree. [Martingale tree calculation](tree.md) explains why one family of constructions for a positive answer faces a cotype obstruction. We have no reduction of general grids to these trees. The scalar predecessor cited in that note matters for assessing originality. These files are mathematical checks and carry no priority claim.
