# Can reversible walks and martingales have different best exponents?

## Dimension bounds for Markov and martingale type · 30 December 2026

[Read the 17-page paper](dimension.pdf) · [LaTeX source](dimension.tex)

How badly can the inequalities fail in finite dimension even when ordinary Rademacher type two stays bounded? The proposed optimal polynomial exponent for Markov and martingale type $p$ is $(1-1/p)/2$ for $1<p\le2$. The upper estimates hold at this power. The examples approach it with any positive loss in the exponent, with a type two bound depending on that loss.

The paper also answers [a 2021 question about putting random signs on martingale differences](https://mathoverflow.net/q/401621). For bounded type two the worst loss in recovering the original sum has polynomial exponent $1/4$ under conditional symmetry and $1/3$ for general martingales. For Banach lattices the general loss lies between $c_s d^{1/3}$ and $C_s(d\log(2d))^{1/3}$, while for Paley–Walsh lattice martingales its order is $\sqrt{\log(2d)}$. The examples for the two settings are different. The paper leaves the optimal unrestricted exponent over all Banach spaces open.

Build with `latexmk -pdf dimension.tex`. Research draft by Willy Nilsson with substantial AI assistance and AI-assisted review. No external referee review, formal verification or priority claim.

## Can extension constants recover the space? · 30 December 2026

[Read the 4-page proof](profiles.pdf) · [LaTeX source](profiles.tex)

**Proposed answer – no.** [Chang, Naor and Ren](https://arxiv.org/abs/2410.21931v3) ask immediately after Question 26 whether two Banach spaces with exactly the same class of targets for Lipschitz extension must be bi-Lipschitz equivalent. [Naor](https://arxiv.org/abs/2609.07564v2) records this question on page 1.

The draft constructs a continuum of separable uniformly convex spaces. Every one has **exactly the same extension constants, both incoming and outgoing, against every metric space**. Yet their Lipschitz retractions recover inclusion among arbitrary subsets of a countable set. In particular no two are bi-Lipschitz equivalent. The proof uses stable variables, weak compactness, differentiation and an elementary calculation in the dual. This question is distinct from the classification of targets for Hilbert space in Question 26 itself.

Build with `latexmk -pdf profiles.tex`. Research draft by Willy Nilsson with substantial AI assistance and AI-assisted review. No external peer review, formal verification or priority claim.

## The spaces with finite Lipschitz self-extension · 30 December 2026

**Which Banach spaces let you extend any Lipschitz map from a finite set into the space to any larger finite set in that space, with uniformly bounded loss?** The proposed answer is precisely the Hilbert spaces up to isomorphism and the $\mathcal L_\infty$-spaces.

* [Type two, cotype two and Lipschitz self-extension](gaussian.pdf) ([source](gaussian.tex), 8 pages). For infinite-dimensional $X,Y$ with $Y$ of nontrivial type, uniform finite extension from $X$ to $Y$ forces superreflexivity of both, type two of $X$ and cotype two of $Y$. The inequalities hold at two. The two tests use opposite sides of the same positive semidefinite matrix. For a source of trivial type, the precise condition is linear injectivity of $Y^{**}$ up to isomorphism.
* [Hilbert-domain extension and superreflexivity of the target](target.pdf) ([source](target.tex), 8 pages). For a Banach target of nontrivial type, finite extension from Hilbert space forces superreflexivity. The proof passes to arbitrary finite metrics with distances raised to $1/2$, and tests a multiscale walk against an ordered family in the dual. This treats one necessary condition in [Question 26 of Chang, Naor and Ren](https://arxiv.org/abs/2410.21931). Their general target characterization remains open here.

For arbitrary subsets the self-extension theorem gives necessary conditions. Sufficiency follows for spaces complemented in their bidual. The older question on extension of **linear** operators from finite-dimensional subspaces remains separate. These papers use the [source-side results](triples.pdf) below. Build with `latexmk -pdf gaussian.tex target.tex`. Research drafts by Willy Nilsson with substantial AI assistance and AI-assisted review. No external referee review, formal verification or priority claim.

## Free group actions and the two type exponents · 30 December 2026

[Read the 8-page paper](actions.pdf) · [LaTeX source](actions.tex)

**The same space can give different optimal growth rates for two classes of isometric actions.** For every $1<r<p\le2$, Theorem 1 constructs a separable superreflexive space of martingale type $r$ and Markov type $p$, both optimal. An affine isometric action of the free group on two generators has displacement comparable to $n^{1/r}$ on every word of length $n$. For actions whose linear parts have relatively compact orbits, the best exponent is $1/p$, and the possible nonnegative lower bounds are exactly the functions $o(n^{1/p})$.

This separates the roles of the hypotheses in the [Naor–Peres cocycle inequality](https://arxiv.org/abs/0708.0853). In general, Markov type alone cannot supply its speed bound. For almost periodic linear parts Theorem 3 gives the bound with the original Markov type constant. Theorem 4 treats every exact sphere. The separation uses the uniform binary-tree estimates from [the pair classification](spectrum.pdf). The additional conclusion for general sequence spaces uses [the extension and Cayley graph paper](converse.pdf).

Build with `latexmk -pdf actions.tex`. This is a research draft by Willy Nilsson with substantial AI assistance and AI-assisted review. It has no external peer review or formal verification. We make no priority claim.

## Markov type from extension, graphs and actions · 30 December 2026

**How much of a space's random walk geometry is visible from its extension properties?** Two research drafts by Willy Nilsson propose converses to Ball's sufficient condition.

* [Markov type and Hilbert-valued extension on finite powers](powers.pdf) ([source](powers.tex), 15 pages). For any metric space $X$, the optimal common constant for extending Hilbert-valued Lipschitz maps on its finite Euclidean powers **equals** Ball's geometric-time Markov type two constant. For $\ell_q$ targets with $q\ge2$ the formula holds at the corresponding Hölder exponent. For $1\le q<2$ we obtain bounds with ratio at most $2\sqrt2$. Proposition 9 and Corollary 10 give a lower bound in every infinite-dimensional target of nontrivial Rademacher type. Section 7 explains the constant-one criterion and distinguishes geometric time from fixed time on a finite metric space. Corollary 13 gives the corresponding identity on Wasserstein spaces over unbounded homogeneous spaces.
* [Markov type and the critical exponent for Hilbert extension](converse.pdf) ([source](converse.tex), 14 pages). On a real Banach space $X$ itself, the supremal Hölder exponent for extension to Hilbert space is $p_{\rm M}(X)/2$, where $p_{\rm M}$ is the supremal Markov type. For infinite-dimensional $X$ and target $\ell_q$ the threshold is $p_{\rm M}(X)/\max(2,q)$. Theorem 2 gives the analogous upper bound using the infimal Rademacher cotype of a general infinite-dimensional target of nontrivial type. Theorems 10, 11 and 13 recover the Markov exponent from local distances on one explicit sequence of finite Cayley graphs and from compression of the free group with almost periodic linear part on $\ell_u(X)$.

**Where the distinction matters.** The finite-powers result includes the endpoint. On an individual Banach space, the general converse at the endpoint remains open in this work. For instance, the second paper alone does not deduce Markov type two from bounded Hilbert-valued Lipschitz extension. The constant-one distinction for finite metrics also leaves the geodesic question open.

Build with `latexmk -pdf powers.tex converse.tex`. Run `python3 check_converse.py` for 5,000 potential inequalities, 126 run expectations, the three-step excess, 1,093 comparisons of path masses and 2,496 degree counts. [These finite checks](check_converse.py) test calculations only. Both drafts received substantial AI assistance and AI-assisted review. Neither has external peer review or formal verification. We make no priority claim.

## Markov cotype and superreflexivity · 30 December 2026

[Read the revised 16-page manuscript](linear-cotype.pdf) · [LaTeX source](linear-cotype.tex) · [Finite checks](check_cotype.py)

**Theorem 1 proposes that a real Banach space is superreflexive exactly when it has linear Markov cotype at some finite exponent.** An equivalent test uses just one mean time. Take an average of the data after a geometrically distributed number of steps of a reversible walk. At any fixed moment greater than one, ask for a uniform strict contraction of its one-step variation relative to the original displacement conditioned on positive time.

The distinction between two definitions is essential. In the linear definition the averaging operator is prescribed. In the metric definition the auxiliary data may be chosen freely. [OpenAI's theorem for $\ell_1$](https://doi.org/10.83295/sqwg-s4mh) shows why the latter alone cannot characterize superreflexivity. The revised Theorem 5 treats metric Markov cotype at **every finite exponent** when the space has nontrivial Rademacher type. It replaces the restricted range in the [previous proof](https://github.com/WillyNilsson/ResearchReplay/blob/7ad92bdc80dc426057074f9f0e34bf9d6f12b7d7/research-notes/02-markov/linear-cotype.pdf) by comparing repetition of one chosen transition against a much longer random product.

**Theorem 6 and Corollary 7 propose a nonlinear characterization.** Among real Banach spaces with nontrivial Rademacher type, superreflexivity is equivalent to admitting a coarse embedding, or a uniform embedding of the whole space, into some metric space of finite Markov cotype. There is also a test by quasisymmetric embeddings of finite subsets of the unit ball with a common distortion function. [Kalton's Theorem 5.1](https://doi.org/10.1093/qmath/ham018) already handles uniformly convex Banach targets, requiring only the unit ball for uniform embeddings. The unit-ball uniform case for general metric targets remains outside our argument.

Theorem 2 gives a quantitative result in the linear case. A linear Markov cotype two bound $A$ implies martingale cotype at an exponent at most $C(1+A^2)$, with a universal constant in the given norm. Its proof adapts the network argument in the pair classification. The ordered constructions in Sections 3 and 5 use the [OpenAI reversible charts](https://doi.org/10.83295/8u3k-23gp).

Build with `latexmk -pdf linear-cotype.tex`. Run `python3 check_cotype.py` for 3,888 grid and letter choices, 5,460 words, 100 dual cancellation identities from the earlier version, 6,300 checks of the piecewise affine maps, and 325 final marker positions. These are checks on local calculations only. The draft by Willy Nilsson has had substantial AI assistance and AI-assisted review. It has no external peer review or formal verification. We make no priority claim.

## Three type exponents and the failure of Lipschitz extension · 30 December 2026

[Read the 18-page manuscript](triples.pdf) · [LaTeX source](triples.tex) · [Finite checks](check_extension.py)

Can Hilbert-valued Lipschitz maps fail to extend on a superreflexive Banach space of Rademacher type two? **The draft proposes yes**, even if the space has martingale and Markov type at every exponent below two. Corollary 15 gives one map on a compact countable set with no Lipschitz extension. Maurey's theorem guarantees a uniform extension bound for linear operators from subspaces of the same domain into Hilbert space.

The draft makes three further claims.

* **Classification.** Let $r,p,t$ denote the critical exponents of martingale, Markov and Rademacher type, respectively. Theorem 1 proposes precisely $(1,1,t)$ with $1\le t\le2$, and $1<r\le p\le t\le2$. All logically compatible endpoint patterns occur. This part uses the pair classification below. The boundary case of Rademacher type two without nontrivial Markov type already follows from James and [OpenAI](https://doi.org/10.83295/8u3k-23gp).
* **Extension.** For each fixed $1\le q<\infty$, a real Banach space is superreflexive if and only if it admits uniformly bounded extension of $\alpha$-Hölder maps into $\ell_q$ at some $\alpha>1/\max(q,2)$. On the examples in the classification the threshold is $p/\max(q,2)$, with the same endpoint behavior as Markov type. See Theorems 11, 12 and 16. The proof of the characterization is independent of the pair classification. It uses ordered charts from OpenAI's Markov type argument and, at $q=1$, [OpenAI's metric Markov cotype theorem](https://doi.org/10.83295/sqwg-s4mh).
* **Duality.** Theorem 17 gives reflexive spaces of Rademacher cotype two with every possible infimal metric Markov cotype, including failure at every finite exponent.

For review, pay particular attention to the forest estimate in Section 2, the transfer from charts to all short paths in Lemma 13, the clipping and sign estimate in Theorem 16, and the currents in Theorem 17. Build with `latexmk -pdf triples.tex`. Run `python3 check_extension.py` for 8,640 tree, data and scale combinations, 199,287 paths with continuations and 16,384 sign tests. These computations check finite steps only. This is a research draft by Willy Nilsson with substantial AI assistance. It has had AI-assisted mathematical review, with no external peer review or formal verification. We make no priority claim.

## Full range of exponents and a quantitative converse · 30 December 2026

[Read the 28-page manuscript](spectrum.pdf) · [LaTeX source](spectrum.tex) · [Finite checks](check_spectrum.py)

The earlier construction below gave a band of examples near equality. **Theorem 1 now proposes the full range.** Write $r$ for the supremum of the martingale type exponents and $p$ for that of the Markov type exponents. The possible pairs are

$$
\{(1,1)\}\ \cup\ \{(r,p):1<r\le p\le2\}.
$$

In particular, there are examples with Markov type two and $r$ as close to one as desired. The draft also gives all allowed choices of whether the two inequalities hold at their suprema. Section 8 identifies the corresponding cotype and Hölder extension thresholds. The exclusion of $r=1<p$ uses [OpenAI's superreflexivity theorem](https://doi.org/10.83295/8u3k-23gp).

**How expensive is a large gap?** Theorem 12 gives a direct quantitative converse at $p=2$. If the Markov type two constant is $M$, then martingale type $1+c/M^2$ holds in the original norm with universal constant. The proof uses a network on a binary tree with conductances between distant levels. The optimal dependence on $M$ is unresolved here.

For review, the main new steps are Lemma 8 on packing chains, Lemma 9 on sampling and Sections 6.1–6.3 on how predictors control a branch chosen after the walk. Theorem 12 in Section 9 can be read independently of that construction. The new manuscript reproduces the relevant earlier proofs with changes and credits the earlier draft. The review reports below refer to that earlier work.

Build with `latexmk -pdf spectrum.tex`. Run `python3 check_spectrum.py` for 40,214 list and horizon pairs and 28 rational network examples. These check combinatorial counts, return identities and the sampled law after dropping both endpoints. They do not prove the uniform estimates. The draft by Willy Nilsson was developed and checked with substantial AI assistance. It has no independent peer review or formal verification. We make no priority claim.

## Earlier manuscript · 29 December 2026

**Proposed answer – yes.** Read [the 28-page manuscript](../../banach-geometry/embeddings/papers/separation.pdf), especially pp. 1–4, 14–16 and 18–22. This written proof has had AI-assisted mathematical checks. There has been no external referee report or end-to-end formal verification. We make no priority claim. [Public version of 29 December 2026](https://github.com/WillyNilsson/ResearchReplay/commit/26930e922814860d5be1d6a94dd6f925f0f4c816).

## What changes

A reversible random walk, started in equilibrium, looks statistically the same when played backwards. A martingale can use its entire history to decide how to make its next fair wager. In a Banach space both tests ask how the distance traveled can grow relative to the sizes of the individual steps. A larger type exponent gives stronger control.

- [Naor, Peres, Schramm and Sheffield](https://arxiv.org/abs/math/0410422), together with Pisier’s smooth renorming theorem, give the implication from martingale type at a power to Markov type at that power. [OpenAI](https://doi.org/10.83295/8u3k-23gp) shows that the existence of *some* exponent above one is equivalent for the two tests. That answers Naor’s earlier qualitative question.
- The present question asks whether the **suprema** of the exponents agree. Theorem 1 gives examples for every $1<p\le2$. For any prescribed upper bound $1+\epsilon$ on the Markov constant at $p$, one can set the supremal martingale exponent to any $r$ in a sufficiently short interval immediately below $p$. At $r$ the martingale inequality itself can hold or fail. In particular Markov type two can coexist with failure of martingale type even at an exponent strictly below two.
- Theorem 2 handles arbitrarily slow divergence at a missing martingale endpoint. Remark 12 describes making the Markov endpoint itself fail. Proposition 13 gives matching bounds up to universal factors on the largest possible gap in reciprocal exponents as $M_2$ tends to one. Corollary 14 gives the dual separation and an extension application.
- The paper leaves open which pairs are possible far from the diagonal. It gives an order estimate for quadratic stability, without determining a leading constant. It gives no general characterization of power-type smoothness by metric conditions.

## Where to look hardest

On a binary tree each new martingale sign chooses the next branch, leaving a long signed sum perfectly aligned. The norm tests even a branch chosen after the whole trajectory has been seen. The hard step is proving that no reversible chain can produce a comparable effect on too many nested scales. Proposition 3 uses a strict saving when combining smaller subtrees. An estimate with an uncontrolled multiplicative constant at every generation would be insufficient.

1. In Section 3, check the change of path weights for a walk killed at a state-dependent rate. A cut can fall where the original killing rate is zero. The reversed suffix formula explains why the denominator is the total exit rate.
2. In Section 4, the positivity on comparisons of an unflagged order is essential. The appendix gives a second, finite proof with a rate. The condition restricting the lifetime relative to a time scale is imposed only on the flags.
3. In Sections 5–6, check the order of the supremum, random cuts, changes of measure and averaging. The compensator argument runs under the original walk. The central interval uses two independent observations of the same prefix. The remaining intervals are ordered separately on the two sides.
4. In Section 7, equation (39) handles all finite lengths, including the endpoint. The replacement along a chosen continuation in each bin must be odd in the current array. Proposition 13 uses approximate polarization and averages of independent copies to handle centered differences that may be asymmetric.

## Review and reproduction

[Recursion](review/audit_recursion.md), [order](review/audit_order.md) and [exponents](review/audit_exponents.md) refer to the [earlier source snapshot](review/reviewed-version.tex) and the [quadratic improvement](review/sharp.tex). They are included to make objections and derivations traceable. Their line numbers refer to those files. In the revised manuscript the extra summand in Remark 12 has its dimensions tied to the growth profile. Unrestricted dimensions could have destroyed the slow growth bound. The revision also clarifies the small-length range, the two-cut calculation, the stopping intervals, the projection to metric cotype and the polarization argument. The order report summarizes the literature search and its limits.

From the manuscript source directory compile [separation.tex](../../banach-geometry/embeddings/source/separation.tex) with pdfLaTeX three times or use latexmk. The file [shared.tex](../../banach-geometry/embeddings/source/shared.tex), TikZ and caption are required. In the [checks directory](../../banach-geometry/embeddings/checks/) run `python3 separation_check.py` with standard Python 3 to check identities using exact fractions on 36 reversible networks and seven binary tree examples. These examples test the formulas. They cannot establish estimates uniform over all chains and depths.
