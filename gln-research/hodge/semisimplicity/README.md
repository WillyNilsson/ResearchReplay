# Testing Frobenius semisimplicity by degenerating double covers

**Willy Nilsson** · Research draft with substantial AI assistance · 29 December 2026

[Read the paper](transfer.pdf) · [LaTeX source](transfer.tex)

**The proposed reduction.** To test Frobenius semisimplicity on all smooth projective varieties over finite fields of a given characteristic, it suffices to test the middle cohomology of a family of double covers of products of two projective spaces over number fields. In the strengthened test the dimension is $3d+2$ with $d$ odd, the whole middle cohomology is absolutely irreducible, and the global Galois image has Zariski closure the full symplectic similitude group. For an original variety of dimension $D$ it suffices to test covers of dimension at most $3D+5$. The most restrictive version tests only the weight of the middle degree inside the kernel of monodromy.

**One cover for many inputs.** Equation (1) on page 2 gives the stronger construction. For any prescribed finite list of smooth projective varieties in the same characteristic, one cover captures all their cohomological degrees as a direct summand, after a common finite residue extension and explicit scalings of Frobenius. The same geometry works at every prime, including the crystalline one. The full global symplectic similitude group can be imposed at any prescribed finite set of primes. We make no assertion that the splitting maps are identical across primes or preserve a Hodge filtration.

The paper constructs a model with two blowups and no triple intersections. In the first exceptional component, two families of planes give an algebraic cycle whose square pushes down to $2(-1)^c$. Its pairing detects the required primitive classes after both differentials on the first page of the weight spectral sequence. The argument includes characteristic two and rational crystalline cohomology.

**Where the conditional step starts.** Theorem 1 is proposed as an equivalence using classical results. Hypothesis 8 is the extra arithmetic input for concluding semisimplicity. It concerns the actual Frobenius operator at a finite place for a globally semisimple geometric representation. Section 6 links the proposed source in the [pinned GLn challenge](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L37681-L37682). We have not verified the entire identification of its formal definitions with the classical objects. The consequences for all smooth proper varieties and [de Cataldo–Haines–Li Conjecture 5.4.1](https://arxiv.org/abs/1602.00645) retain this hypothesis. The latter implication also uses the reduction given in their paper.

**A narrower sufficient input.** The [companion note and Lean files](../interface/) derive the restricted test in (iv) from explicit arithmetic statements about good-place polynomials. This uses crystalline invariants at the coefficient prime. The formal implications have been checked with the upstream specification import, which contains proof placeholders. The classical comparison is written out.

**Checks and scope.** Separate AI-assisted reviews covered the two blowup charts, special residue characteristic, Gysin pairing, crystalline comparison and Hilbert specialization. No external peer review, Lean verification of the reduction, or priority claim. No claim to prove the Tate conjecture.

Build with a current TeX Live installation by running the following command in this directory.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error transfer.tex
~~~
