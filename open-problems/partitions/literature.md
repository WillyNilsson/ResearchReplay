# Circular partitions of polygons

## Statement and source

The target conjecture appears on page 19 of Mirela Damian and Joseph O’Rourke, [Partitioning Regular Polygons into Circular Pieces I — Convex Partitions](https://arxiv.org/abs/cs/0304023v2). The short version appeared at CCCG 2003. The extended paper gives the precise formulation in §5.4.

> Conjecture 1 The optimal aspect ratio for a partition of a square into convex pieces with tangent indisks along the sides of the square is γ* ≥ 1.28939.

Section 1.1 uses ratios of smallest enclosing to largest inscribed circles. Section 5.4 describes each indisk touching a side as tangent to its neighbors on that side. The original paper imposes no condition of concentricity. Its Lemma 18 places a common tip as high as possible on a separating tangent. The conjecture places no such requirement on the tip. Our construction keeps actual largest inscribed disks tangent to their neighbors and to the corresponding sides. The extra pieces do not touch the square boundary.

Section 6, item 6 asks for an extension of these results to all convex polygons and then to arbitrary polygons. Our angle formula treats all triangles, all convex quadrilaterals, every convex polygon with a sufficiently small angle and a wider class when the pieces must be small. The distinct sharp result for countably many pieces applies to closed polygons with the union equal to the whole polygon, including every boundary point. No solution of the full extension problem is claimed.

## Other work and scope of priority

- [The Open Problems Project, problem 59](https://topp.openproblem.net/p59) records the optimal square problem, with revision date 17 December 2026. **The unrestricted finite square problem has a prior solution.** The current status of this listing in isolation does not establish openness.
- Kish, [The optimal aspect ratio of convex partitions of a square](https://hexagonmath.org/abs/2612.06099v1), Hexagon 2612.06099v1, posted 22 December 2026, PDF dated 23 December. Theorem 1 proves the exact finite square infimum and nonattainment. The definition on p. 1 restricts to finite partitions. The conformal filling construction uses a hexagonal mesh and 108-degree angles, also prominent in our construction. We checked the theorem statements, proof structure and scope. We have not independently certified all the numerical certificates in Kish's paper.
- Alec Kriebel, [Draft PR 1325](https://github.com/AlecKriebel/Math/pull/1325), publicly posted 13 October 2026. The summary describes improvements to the unrestricted lower bound argument, small explicit examples, a boundary construction and a partial interior covering. The summary explicitly disclaims a refutation of the tangent conjecture by its local example, and excludes arbitrary infinite-partition equivalence. Both this and the Kish preprint are public research documents. No peer-review status is assumed.
- Claudia Obermaier and Markus Wagner, [Towards an evolved lower bound for the most circular partition of a square](https://doi.org/10.1109/CEC.2009.4983115), CEC 2009, study computational methods.
- [Part II](https://arxiv.org/abs/cs/0412095) by Damian and O’Rourke changes the allowed pieces to nonconvex ones. The indisk and circumdisk constraints alone do not ensure that a result transfers between these two problems.

## Search coverage and limitations, 26–27 December 2026 UTC

Searches included the original paper and the records above, citation lookups through Semantic Scholar and OpenAlex, recent arXiv discrete geometry records and targeted arXiv, Hexagon, IsItSolved and DataCite queries. Phrases included “tangent indisks”, “circular pieces”, “most circular partition”, “circular partitions of triangles”, “aspect ratio of polygonal partitions”, “convex partition” with “inradius”, “circumradius”, “triangle”, “quadrilateral”, “square” or “aspect ratio”, and the lower-bound constants. We also checked the public file index and ranking of [kiwi-math-slopdrop](https://github.com/aadrianvv/kiwi-math-slopdrop) and looked for MathOverflow and GitHub references.

No prior resolution of Conjecture 1 or of the angle formula for arbitrary triangles and convex quadrilaterals was found in the records examined. The searches have gaps. Several IsItSolved queries failed, Brave returned rate limits on square searches, and other general web searches had limited usable results. Metadata queries can miss unpublished or unindexed work. This is a dated search report, not a proof of novelty.
