# Jet spaces and integral coefficients of smooth cobordism

Willy Nilsson, with substantial AI assistance from ChatGPT and Codex. Research draft, January 2027. No priority claim.

[Paper](jets.pdf) · [LaTeX source](jets.tex) · [Finite checks](check_jets.py) · [Transcript](check_jets.txt)

The draft gives a proposed proof that $A_d(k)=0$ for every field $k$ and every $d>0$, where $A_d$ is the additive group of marked smooth projective cycles over a point. It deduces the integral Lazard coefficient isomorphism for the smooth cycle presentation specified in Section 1.

The new step is divisibility at the characteristic prime $p$. For the other primes the paper uses [Cyclic covers, cobordism coefficients and middle pairings](../cyclic/). For the cycle identities it uses [Curvilinear projections and coefficients of algebraic cobordism](../cobordism/), Sections 2–3. The derived coefficient comparison in the first of those papers retains the inversion of the characteristic exponent.

## Construction

Given $X$ smooth projective of positive dimension $d$ in characteristic $p$, take the scheme $J$ of jets of length $p$. With parameter $u$ the reparametrization

$$
t\longmapsto (1+us)t+s,\qquad s^p=0
$$

interpolates between multiplicative translation and additive translation on the truncated parameter. Weighted projectivization of the quotient produces a compactification of $J/\mu_p$. On the nonconstant jets the translation action is free. The remaining scaling stabilizers at infinity are tame, allowing [Bergh–Rydh destackification](https://arxiv.org/abs/1905.00872v1).

Near the constant jets the quotient has an explicit local fan. A character line over its resolution gives a cyclic hypersurface in a projective line bundle. Inseparability allows singularities at infinity. Section 4 cuts with the zero section first, restricting the entire calculation to supported intersections on smooth projective schemes. The coefficient from this calculation is prime to $p$ by the Newton polyhedron congruence in the [cyclic cover paper](../cyclic/).

## Verification

Run the following with a standard LaTeX installation and Python 3.9 or later.

```sh
latexmk -pdf -latexoption=-no-shell-escape jets.tex
python3 -B check_jets.py
```

The script checks 1,834 coefficient matrices of the infinitesimal group law and 118,281 nonconstant jet coefficient lists at infinity. It computes exact monomial lengths in nine cases, including 18 normal weights in characteristic three. The group-law tests retain the nilpotent parameters. These are finite consistency checks only.
