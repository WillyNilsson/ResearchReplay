# De Rham Wu classes and Frobenius square classes

**Willy Nilsson** · Research draft developed with substantial AI assistance

[Paper](wu.pdf) · [LaTeX](wu.tex) · [Lattice checks](check_ej.py) · [Chern checks](check_wu.py)

**The question.** For a smooth proper variety over $\mathbf F_q$ of even dimension $2m$, let $\Phi$ be the monic characteristic polynomial of geometric Frobenius on middle cohomology twisted by $m$. Let $b$ be its degree and $a(X)$ the abstract Hodge exponent of [Elsenhans and Jahnel](https://arxiv.org/abs/1106.3953v3). Their Theorem 1.9 says that $(-2)^b q^{a(X)}\Phi(-1)$ is a rational square for odd characteristic. Remarks 1.10(i) and 2.14 discuss the missing case at two.

**Proposed results**

* Theorem 1 computes the middle intersection form on the diagonal in de Rham cohomology in characteristic two. Its characteristic class has an explicit integral Chern polynomial lift. The formula includes classes that do not lift to integral crystalline cohomology.
* Theorem 2 extends the square theorem to characteristic two. It also gives valuation parities for the spinor norm and for the discriminant of the full generalized $-1$ space, even at a root. Section 7 applies this to cubic fourfolds over every finite field.
* Theorem 3 computes the parity of $a(X)$ over every perfect field from Betti numbers and coherent Euler characteristics. The proof keeps both arrows in a single cone over the Witt ring to avoid losing parity over fields of even residue degree. The two integers compared here can differ.
* Section 8 gives an additional argument for odd primes, a pushforward formula for syntomic reduced powers and a Chern formula for pairings with iterated de Rham cup powers.

**Inputs and scope.** The paper uses [Carmeli and Feng, v2](https://arxiv.org/abs/2507.13471v2) as an external mathematical input. Their arithmetic Wu theorem is stated at two. The odd-prime argument in Section 8 uses their equivariance and deformation results and is separate from Theorems 1–3. Section 4 gives a second deduction of the fixed lift needed for Theorem 2 from finite-level alternation. No general semisimplicity, Tate or standard conjecture is assumed. The spinor assertion computes valuation parity only. This is a written proposal without external peer review or formal verification. The literature search is incomplete and no priority claim is made.

**Reproduction.** Run the scripts with assertions enabled in Python 3. The first needs SymPy. The second uses the standard library.

~~~sh
python3 check_ej.py
python3 check_wu.py
latexmk -pdf -halt-on-error wu.tex
~~~

The checks include 130 rational isometries at six primes, 65 isometries with a negative root, five with a nontrivial Jordan block there, 1,560 power-distance comparisons and one control failure without a fixed lift. The second script checks 7,821 Chern identities in the Chow rings of $\mathrm{Gr}(2,N)$ for $3\le N\le22$ at six primes, including 1,958 nonzero integrals. These are finite consistency checks. They do not address nonalgebraic classes, arithmetic duality or the comparison of operations.
