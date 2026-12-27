# Questions, comparisons and search coverage

Checked on 27 December 2026 UTC. This is a research record. A literature search cannot certify priority.

## Problem statements

**Juschenko, Matte Bon, Monod and de la Salle.** [Extensive amenability and an application to interval exchanges](https://arxiv.org/abs/1503.04977v1), [journal version](https://doi.org/10.1017/etds.2016.32). Question 1.11 on page 6 of the arXiv text asks whether polynomial growth of the orbital Schreier graph of a finitely generated transitive action implies extensive amenability. The question itself does not specify whether the bound is uniform over the centers. The following paragraph explicitly mentions uniform subexponential growth. Theorem A settles the version with ordinary ball growth at a fixed root, with the exact upper-envelope threshold. All fixed roots in our examples satisfy the bound. The constants depend on the root. The uniform version remains open here.

Their Theorem 4.2, from [Juschenko, Nekrashevych and de la Salle](https://arxiv.org/abs/1305.2637), gives recurrence as a sufficient condition. We use it with the Nash–Williams criterion for the sufficient half of Theorem A. The affine action criterion and switch-walk-switch interpretation are also previously established, see Proposition 4.1 and Theorem 3.14 of the first reference. The proposed new direction is the construction when the rooted volume series converges and its measured and quantitative extensions.

**Chaudkhari, Juschenko and Schneider.** [Amenable equivalence relations, Kesten's property, and measurable lamplighters](https://arxiv.org/abs/2212.00348v3), version 3 dated 6 March 2026. All question numbers and page numbers below refer to that version.

| Location | Original scope | Manuscript response |
|---|---|---|
| Question 4.14, p. 19 | Does skew-amenability imply the Kesten property? | Theorem D gives counterexamples, including a Polish group that is also amenable. It proves positive results for local generation or a law generating a dense subgroup. |
| Question 5.5, p. 22 | Is the action on almost every orbit extensively amenable if the relation is amenable and the measure invariant? | Theorem B(i) gives failure on every orbit in an ergodic hyperfinite probability-preserving action. |
| Question 5.6, p. 23 | Must two averaged inverted-orbit quantities decay subexponentially under the additional ergodicity assumption? | Theorem B(ii) gives exponential decay of both for one generating law, using any sufficiently small positive range threshold for the second. |
| Introduction to Section 6, p. 23 | Kesten property for the measurable lamplighter of the ergodic amenable probability-preserving relation | Theorem B(iv) gives a negative answer. Corollary 4.2 transfers both obstructions to every ergodic countable Borel probability-preserving relation on a nonatomic standard probability space. |
| Question 6.2, p. 28 | Are the full and countable-dense versions of the measurable lamplighter always skew-amenable? | Section 4.3 gives failure for the full group and counterexamples among countable dense subgroups. The claim is existential for the choice of dense subgroup. |
| Question 6.7, p. 33 | Are the two limiting rates independent of the starting point? Does amenability of the graph or uniform polynomial growth suffice? | Theorem C gives dependence of both rates even in one ergodic probability-preserving example with amenable graphs, a finitely supported generating law and very small rooted volume. The uniform polynomial clause is not resolved. |

Their Theorem 6.1 supplies the basic topology, amenability and contractibility of the measurable lamplighter in the case used here. Their Theorem 6.3 gives the connection used in Section 4.2. Corollary 6.5 gives an earlier non-Kesten example with a quasi-invariant measure, via the free group boundary. In our example the probability measure is invariant. The matching theorem used in Section 6.3 is [Juschenko and Schneider, Theorem 5.5](https://arxiv.org/abs/2012.09504v2).

## Nearby work

- [Juschenko and de la Salle, Theorem 4.1](https://arxiv.org/abs/1301.4736v4) exclude infinite countable Kazhdan subgroups in the wobbling group of a space of uniform subexponential growth. This limitation affects any attempt to use our horizontal expansion directly in that setting.
- [Garban, Question 1.9](https://arxiv.org/abs/1804.01981v4) concerns the full wobbling group of a lattice. His exclusion process and diffuse extensive amenability involve more general increment laws. The present paper works with finitely supported laws on an action with nonuniform growth. It gives no answer to the corresponding lattice or interval-exchange problems.
- [Bartholdi, On extensive amenability of algebras](https://arxiv.org/abs/2610.00364v2) proves a subexponential-growth criterion for Lie algebra modules in Proposition 5.4. The Lie action differentiates one factor at a time. This does not yield the corresponding statement for orbital graphs of group actions.
- [Juschenko, A note on non-amenability of Thompson's group F](https://arxiv.org/abs/2612.04474v1) uses a recursion on finite subsets for an action on dyadics. The mechanism and the growth hypotheses differ.
- The abstracts for [Chaudkhari's thesis](https://doi.org/10.26153/tsw/49968) and [Szőke's thesis](https://doi.org/10.5075/epfl-thesis-9407) address closely related topics. Their repository pages could not both be accessed reliably. They are not represented here as full-text checks.
- Zenodo [22845235](https://doi.org/10.5281/zenodo.22845235) and [22743603](https://doi.org/10.5281/zenodo.22743603) concern skew-amenability of path, loop or gauge groups. No direct answer to the above questions was identified there.

## Search coverage

- Queried arXiv export and title search using extensive amenability, extensively amenable, wobbling group, inverted orbits, Kesten property, skew-amenable, measurable lamplighter, the author surnames and combinations with equivalence relations, topological full groups and polynomial growth. Checked the primary texts above. Some broad query attempts received rate limits.
- Searched Hexagon for individual terms and phrases including extensive, amenability, amenable, Juschenko, Chaudkhari, lamplighter, Kesten, hyperfinite, wobbling, inverted orbits, Schreier, skew-amenability and equivalence relation. Also filtered the paginated math.GR, math.DS and math.PR sets by relevant terms. Retrieval totals were 422, 539 and 1,182 records, with overlap. A keyword match on Thompson's group concerned a different problem.
- The Zenodo API denied the direct queries. DataCite with DOI prefix 10.5281 returned no records for the exact phrases extensive amenability, extensively amenable, wobbling group or inverted orbits combined by OR. Broader queries included Kesten, skew-amenability, measurable lamplighter, Schreier graphs, full groups, amenable actions and amenable equivalence relations.
- Also examined Semantic Scholar citation metadata for the principal extensive amenability and wobbling papers, zbMATH, Crossref, MathOverflow and records from CertXiv. Some provider calls, notably OpenAlex and some Semantic Scholar requests, were rate limited. A citation index can lag recent versions or miss unindexed work.
- Checked the available GitHub KiWi Math Slopdrop ranking of titles and summaries for the principal authors and terms including extensive amenability, lamplighters, Kesten, Schreier and wobbling groups. No direct overlap surfaced. This is a title and summary check, not a full-text review of every submission.

No earlier paper resolving these specific claims was found in the accessible material. The rooted versus uniform distinction is essential and further priority checks remain appropriate.
