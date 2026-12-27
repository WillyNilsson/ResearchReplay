# The exponential rate of chromatic numbers with several forbidden distances

Prepared for Willy Nilsson with AI assistance. We make no claim of priority. Literature searches are incomplete.

[Read the paper](rate.pdf) · [Standalone TeX](rate.tex) · [Sources and proof review](review.md)

Let L(r) be the largest chromatic number of a finite planar point set where points are adjacent exactly when their distance is on a prescribed list of r positive numbers. Let ρ be the supremum of upper densities of measurable subsets of the plane avoiding distance one.

Earlier work settled the polynomial-versus-exponential question in [Erdős problem 706](https://erdosledger.com/problems/706) and gave the lower bound ρ⁻ʳ. Theorem 1 proves

**ρ⁻ʳ ≤ L(r) ≤ C r log(2r) ρ⁻ʳ.**

The upper bound holds for Borel colorings of the whole plane. Thus the exponential base is exactly 1/ρ in both models, including if the lists are restricted to powers of one integer allowed to depend on r. The numerical value of ρ and boundedness of ρʳ L(r) remain open here.

## Results and dependencies

- **Sections 1–3** give a short qualitative rate proof, a quantitative density approximation and a first covering estimate. A measurable set can achieve density at least ρ − ε while avoiding every distance within exp(−C/ε) of one.
- **Sections 4–5** give a density product estimate uniform in the number of well-separated clusters and a coloring using staggered grids. The integer powers 1, q, …, qʳ⁻¹ for any integer q ≥ exp(Cr) have ordinary and Borel chromatic numbers within constant factors of ρ⁻ʳ.
- **Section 6** proves the stated upper bound at arbitrary scales. A common shift of a grid on the logarithmic scale determines the groups of lengths to cover at the same time. The proof uses the expected total cost over all lengths and needs no independence between their offsets. Theorem 10 includes higher dimensions and finite or compact clusters.
- **Sections 7–8** specify the transfer results used for ordinary chromatic lower bounds. They give finite witnesses and show that ρʳ L(r) is nondecreasing. If L∞(r) is the largest number of colors forced at arbitrarily large separation, then ρʳ L∞(r) converges to a positive finite constant. The unrestricted upper bound and the density estimates do not require a transfer result.

## Reproduce the checks

Use pdfLaTeX with AMS, Latin Modern and standard formatting packages. Both Python checks use only the standard library with assertions enabled.

~~~
pdflatex -halt-on-error rate.tex
pdflatex -halt-on-error rate.tex
pdflatex -halt-on-error rate.tex
python3 check.py
python3 shifts.py
~~~

Compare [check.txt](check.txt) and [shifts.txt](shifts.txt). These test a rational recurrence, finite grid assignments including boundary cases, and a discrete model of the shift argument. The real-parameter estimates rely on the written proofs. This draft has not undergone independent journal review or formal verification.
