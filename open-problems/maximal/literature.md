# Literature and priority notes

Search date 27 December 2026 UTC. This is a working research record. A literature search cannot certify originality.

## Scope of the problem

Stein and Strömberg, [Ark. Mat. 21 (1983), 259–269](https://doi.org/10.1007/BF02384314), posed the dimension-free weak question for **Euclidean** balls. Their upper bound for centered dilates of general symmetric convex bodies is of order $d\log d$. Stein's ICM question (a) is likewise Euclidean. The central target here is the extension to other norms.

For Euclidean balls [Spector and Stockdale, arXiv:2609.05377v2](https://arxiv.org/abs/2609.05377v2), Theorems 1.1 and 1.2, gave the intermediate upper bound $O(\sqrt d\log d)$. [Wang, Yu, Zhang, Zhang and Zhao, arXiv:2612.15441v4](https://arxiv.org/abs/2612.15441v4), Theorem B on p. 5, announce a dimension-free bound. We have checked that the statement covers the Euclidean centered weak $(1,1)$ norm used in this paper. We did not independently verify their 142-page preprint. The two positive implications of our Corollary 4 use its conclusion as an explicit hypothesis. None of the lower bounds or formal proofs depends on that preprint. This project makes no claim to a new solution of the original Euclidean problem (ProofAtlas #409).

## Direct overlaps and distinctions

- [Aldaz](https://arxiv.org/abs/0805.1565), [Aubrun](https://arxiv.org/abs/0902.4305) and [Iakovlev–Strömberg](https://doi.org/10.4310/MRL.2013.v20.n5.a7) are successive lower bounds for the weak cube constant. The last theorem, on p. 908, gives order $d^{1/4}$.
- [Yibo Peng, Haotian Tang and Zhihao Zheng, Hexagon 2612.03476v1](https://hexagonmath.org/abs/2612.03476v1), Theorem 1.1, already give $\liminf C_d/\sqrt d>0.28838$ by finite product grids and a ballot estimate. This direct overlap surfaced in a second independent search. Theorem 1 in our paper gives an alternative periodic construction and a probability estimate shared with the other results. The square-root exponent for cubes belongs to the preceding work. The radii used by their proof are also localized, so we make no priority claim for localization of the cube result.
- [Müller (1990)](https://msp.org/pjm/1990/142-2/pjm-v142-n2-p07-p.pdf) and later [Bourgain](https://arxiv.org/abs/1212.2661) concern strong norms above exponent one. [Mirek, Niksiński, Szarek and Wróbel, arXiv:2612.25621](https://arxiv.org/abs/2612.25621) announce such bounds over unconditional convex bodies. These are compatible with divergence at weak $(1,1)$.
- [Wu, arXiv:2612.32660](https://arxiv.org/abs/2612.32660) studies short-interval strong norms over Euclidean balls. [Zenodo 22729182](https://doi.org/10.5281/zenodo.22729182) treats strong-type bounds for lattice power balls above exponent one. Several Zenodo deposits concern improved explicit planar square constants. Those concern a fixed dimension.
- The negative-type criterion for positive definiteness is classical (Schoenberg). We only need the easy direction, proved by scaling and differentiation in Section 6. The new connection proposed here is from a sign change of one projected Fourier transform to failure of dimension-free centered maximal estimates on tensor powers. The quantitative argument also uses a warped Chebyshev factorization to obtain a logarithmic lower bound.
- The near-Euclidean obstruction uses explicit unconditional bodies, including bodies with uniformly bounded Hessian above and below for the squared norm. The elementary clipped family already suffices for the qualitative threshold. The oscillatory family gives the polynomial estimate of Theorem 3. No matching earlier estimate was found in the searches below.

## Search coverage and limits

We checked titles, metadata and selected primary texts through the following sources.

- arXiv search, the export API, DataCite DOI metadata and the recent preprints linked above. Queries combined weak type, dimension, centered or centred maximal, Hardy–Littlewood, power balls, tensor powers, convex bodies, Aldaz, Iakovlev, Strömberg and negative type. Some general API searches returned rate-limit errors. More selective queries and direct article links were used as well.
- The Hexagon API was searched for individual phrases including *weak type*, *weak-type*, *centered cubes*, *maximal function*, *maximal operator*, *Hardy-Littlewood*, *Hardy–Littlewood* and *negative type*. The paginated result sets for *maximal*, *cubes*, *weak*, math.CA and math.FA were checked by title and abstract keyword filters. At retrieval they contained 516, 131, 617, 494 and 474 entries respectively, with overlap. A single first page for a broad term such as *cubes* missed the Peng–Tang–Zheng paper.
- The Zenodo API returned access errors on direct queries. DataCite searches filtered to DOI prefix 10.5281 included 43 records for the two hyphen forms of *Hardy-Littlewood maximal*, and 80 for maximal operators, functions or averages combined with dimension, Euclidean balls or weak type. Other searches included *Banach–Mazur*, *tensor powers*, *weak (1,1)*, *maximal*, *convex bodies* and *power balls*.
- Citation and bibliographic checks included Semantic Scholar, Crossref and OpenAlex for the classical cube papers, and references in the 2026 preprints. General search endpoints were intermittently rate limited.
- The available KiWi GitHub Math Slopdrop ranking was searched by title and summary for maximal functions, the weak endpoint, cubes, Strömberg, Aldaz and Banach–Mazur. It yielded no direct match. This does not constitute a full-text search of every repository or of unpublished manuscripts.

These checks reduce the risk of overlooking similar work. Further expert verification of the quantitative arguments and independent priority searches remain appropriate.

