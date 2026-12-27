# Open problems and related results

Public research archive maintained for Willy Nilsson. These working papers, proofs and checks were developed with substantial AI assistance. They are open to correction and independent review. **We make no claim of priority for any result.** Literature searches are incomplete, and another proof may exist or be under review.

## Manuscripts

| Question and source | Manuscript | Evidence and scope |
|---|---|---|
| Baudier and Lancien, [Problem 27](https://arxiv.org/abs/2512.00817v1), p. 256 | [A sharp coarse embedding of c₀ into a space with separable bidual](universal/paths.pdf) | [Lean](universal/lean/) proves existence at every distance and sharp coarse distortion three. |
| Kalton, [Problems 6.1 and 6.2](https://doi.org/10.1093/qmath/ham018) and [Baudier, Schlumprecht and Zsák, Problem A](https://arxiv.org/abs/2309.11391v1) | [Stable metrics at arbitrary density and weak compactness](kalton/stable.pdf) | [Lean](kalton/) proves the arbitrary-density reflexive theorem, sharpness and optimal controls. The extension to relatively weakly compact sets is in prose. [Li](https://hexagonmath.org/abs/2612.09246v1) also has the separable result and sharp constant. |

## Which numbering system?

[ProofAtlas](https://www.proofatlas.ai/open-problems/) ranks can change. In the edition checked on 27 December 2026, [rank 418](https://www.proofatlas.ai/open-problems/#problem-coarse-embedding-separable-reflexive-banach-spaces-stable-metric-spaces) is the separable coarse case of Kalton's question. [Rank 27](https://www.proofatlas.ai/open-problems/#problem-the-fontaine-mazur-conjecture-on-geometric-galois-representations) is the Fontaine–Mazur conjecture and is unrelated to the book's Problem 27. The earlier [Borel project](../proofatlas/borel/) addresses [rank 466](https://www.proofatlas.ai/open-problems/#problem-borel-equidecomposition-of-equal-measure-bounded-borel-sets-in-r3).

## Reading and reproducing a draft

Each folder identifies the source question, the strength of the conclusion and any limits on verification. An accompanying Lean project covers the declarations listed in that project's guide. Finite tests, where supplied, have their own narrower scope. Neither a proof checker nor a literature search establishes originality or peer review.

Use a commit permalink for the version you cite. The [version notes](HISTORY.md) separate public commits from private working dates. [SHA256SUMS](SHA256SUMS) records the current files. Run `sha256sum -c SHA256SUMS` from this directory. The older checks at the repository root are independent.
