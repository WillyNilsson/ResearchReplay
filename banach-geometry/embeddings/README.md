# Embeddings of mixed norms and general metric spaces

Research drafts prepared for Willy Nilsson with substantial AI assistance from ChatGPT and Codex. The versions here are dated 28 December 2026. **No claim of priority is made.** Literature checks were targeted and incomplete. The arguments have been through internal AI-assisted review. None of these manuscripts has been formally verified in full or externally peer reviewed.

## Reading guide

Start with the [ordered exponent test](papers/patterns.pdf) for a common explanation of several mixed-norm embedding results. The [cotype paper](papers/endpoint.pdf) addresses a different question about universal targets and can be read independently. The [preceding six manuscripts](../README.md) remain available in their original versions.

| Manuscript | Main claim to check | Source |
|---|---|---|
| [An ordered exponent test for nonlinear embeddings of mixed norms](papers/patterns.pdf) | Theorem 1 gives a finite test for coarse, uniform and power embeddings into finite iterations of Lebesgue spaces. Section 4 compares the information carried by the rows of a source array and the levels of the target. | [TeX](source/patterns.tex) |
| [One-distance gaps and forced snowflakes in Lebesgue spaces](papers/rigidity.pdf) | For separable Banach sources, separating one sphere strictly above the oscillation at zero suffices for simultaneous coarse and uniform embeddability into the same Lebesgue target. An outer exponent above two forces a specific power of the distance. | [TeX](source/rigidity.tex) |
| [Mixed norms with a sequence space outside a function space](papers/atomic.pdf) | Replacing the first Lebesgue factor by a sequence factor changes the answer. Theorems in Sections 1, 10, 11 and 12 give the classification, a two-power formula for simultaneous bounds in the stated cases and an integral comparison for discontinuous maps. | [TeX](source/atomic.tex) |
| [Simultaneous distance bounds at coincident exponents in mixed Lebesgue spaces](papers/corners.pdf) | Section 5 gives a complete test up to constants for lower and upper distance bounds into two-level function targets. Sections 6 and 7 study logarithmic penalties for longer lists. | [TeX](source/corners.tex) |
| [Snowflakes of Lebesgue spaces and compression into sequence spaces](papers/martingale.pdf) | Every strict snowflake of $L_q$ admits a bi-Lipschitz embedding into $\ell_q$ for $1\le q\le 2$. The compression exponents of every metric source into these two targets agree. Sections 6–9 treat sum metrics, sharp sequence distortion and the leading constant for diffuse sources. | [TeX](source/martingale.tex) |
| [Cotype, compression and exact metric universality](papers/endpoint.pdf) | The optimal compression for universality at cotype two is logarithmic. Section 4 constructs one separable Schur space for all separable metric inputs, preserving $\log(1+d)$ exactly for $d\ge1$. Sections 6–9 treat simultaneous distance bounds. | [TeX](source/endpoint.tex) |
| [Strong Hilbert embeddings into Ferenczi’s space and other Banach targets](papers/hilbert.pdf) | Hilbert space embeds simultaneously uniformly and coarsely into $F_2$ and into its dual. This treats a named candidate in Baudier, Lancien and Schlumprecht’s Problem 5.1. The question for general superreflexive targets remains open here. | [TeX](source/hilbert.tex) |

## Examples and scope

* For $2<p<s<t$, both powers $p/t$ and $p/s$ of distance on $\ell_p$ admit isometries into both $L_s(L_t)$ and $\ell_s(L_t)$. Their pointwise minimum can be realized up to constants in the first target only. See Section 11 of the ordered test and Section 10 of the sequence-outer paper.
* At $2<p=s<t$, even $L_p(L_t)$ cannot realize $\min(d,d^{p/t})$ up to constants. Section 1 of the paper on coincident exponents gives a sharp logarithmic correction at short distances. The example near the end of that paper has losses at both ends.
* For $0<\theta<1$, the infimal distortion of the $\theta$-power of the distance into $\ell_1$ is $2^\theta$ from $\ell_1$ and is asymptotic to $1/((1-\theta)\log 2)$ from $L_1$ as $\theta$ tends to one. The second statement gives a limit. The optimal value at a fixed power from $L_1$ remains undetermined here.
* The distinction between a map having a gap and a target admitting an embedding matters. A gap means that the infimum of image distances on one exact sphere strictly exceeds the limiting oscillation at zero. The conclusions can use a different map.
* The [earlier counterexample](../../open-problems/coarse/) deals with the implication from coarse to uniform embeddability. The unrestricted reverse implication between arbitrary Banach spaces is left open.

The mixed-norm program takes up [Naor and Schechtman, Section 3](https://arxiv.org/abs/1501.05213v2), including the family discussed immediately before Question 3.2 in the preprint, numbered Question 2 in the journal. The martingale paper gives affirmative answers to [Albiac and Baudier, Questions 6.1 and 6.2](https://arxiv.org/abs/1206.3774v2) and compares [Baudier’s compression tables](https://arxiv.org/abs/1210.0588v3). On cotype, compare [Broadbent](https://hexagonmath.org/abs/2612.02361v1) and [Cheng and Liu](https://arxiv.org/abs/2612.09743v1). These references identify formulations and related work. They do not establish that a question was still open at the date of the draft.

## Reproducing the manuscripts

Run `python3 verify.py` from this directory with pdfLaTeX and Poppler installed. The script checks the [digests](SHA256SUMS.txt), compiles each source three times with [shared.tex](source/shared.tex) and compares the extracted text of each page with its archived PDF. Running titles and pagination are applied separately and the comparison omits the margins. Tool versions can affect layout and extraction. These checks cover document reproduction only.

Use [the history of this directory](https://github.com/WillyNilsson/ResearchReplay/commits/main/banach-geometry/embeddings/) to identify specific public versions.
