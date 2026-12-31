# Hodge levels and abelian realization on products of abelian varieties

**Willy Nilsson** · Research draft with substantial AI assistance · 31 December 2026

[Read the paper](level.pdf) · [LaTeX entry point](level.tex) · [Arithmetic checks](check_level.py)

Proposed proofs awaiting external review. No priority claim or formal verification.

A Hodge structure with terms of types $(p,q)$ has level $\max |p-q|$. Level is a lower bound for the cohomological degree in which that structure can occur after a Tate twist. We ask how far the degree can actually be lowered if one is free to use **any complex abelian variety** as the new source.

## Main claims

* Theorems 4, 10 and 11 give a finite test, an integer optimization for the minimum degree, and a classification of when the level is always attained on all powers of the original variety. The Hodge group and its circle are inputs. The general criterion uses a graph of simultaneous activity, a condition on type A factors, and a compatibility test on orthogonal signs and the center.
* Theorem 12 gives the sharp maximum at level two in every dimension $g$. It equals $2\max(1,\lfloor(g-1)/2\rfloor-1)$. Thus up to dimension six the answer is always two, even allowing arbitrary powers. From dimension seven onward it can be larger.
* Corollary 15 computes the largest ratio of minimum degree to positive level in each dimension and the exact limiting ratio as the level grows. Theorems 13 and 16 give joint bounds sharp except possibly for some pairs where both parameters are two modulo four. Proposition 17 isolates a necessary signed-permutation condition for a gap in those bounds.
* There are simple varieties with the largest possible minimum degree on the variety itself at level four, even though the ordinary Hodge conjecture on all powers follows from divisor generation. Products of fourfolds give examples where every proper subproduct admits the desired degree lowering, yet the full product has unbounded gaps. The proof of ordinary Hodge for the fourfold products uses Markman's theorem.

## Interpretation and checks

Failure of abelian realization does **not** refute the generalized Hodge conjecture. Other smooth projective varieties may supply the required cohomology. The geometric applications specify which ordinary Hodge inputs they need.

Run `latexmk -pdf -halt-on-error level.tex` and `python3 check_level.py` from this directory. The latter checks small integer balances, translation costs, weighted graph colorings and arithmetic bounds. These tests do not verify the general arguments or the geometric constructions.
