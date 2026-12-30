# Which stability conditions admit an ample comparison?

**Willy Nilsson** · Research draft with substantial AI assistance · 30 December 2026

[Paper](boundary.pdf) · [LaTeX](boundary.tex) · [Exact arithmetic checks](check_boundary.py) · [Companion paper](../phase-order/)

For a smooth projective complex surface and a numerical stability condition with full support, the paper gives an if-and-only-if criterion for an ample line bundle $L$ whose inverse twist never increases the largest Harder–Narasimhan phase. This refines [Chunyi Li's question recorded by Braun](https://arxiv.org/abs/2612.07360v1) after Braun's counterexample to the literal converse.

* **Theorem 1** gives the criterion in terms of semistability and subobjects of point sheaves, the imaginary divisor, and one equality at an isotropic boundary.
* **Theorems 2 and 3** describe the geometry of the null curves and characterize the real-valued case by tilting bundles. The real case and the propagation of one ample comparison to a translate of the nef cone work in any dimension.
* **Theorem 14** gives the connected components of the surface locus by a finite weight test for each tilting heart. Every component is contractible.
* **Theorem 15** computes exactly which individual twists work at the isotropic boundary of any projective line bundle over a curve. This supplies examples where the extra scalar test is essential.

The proofs use the common point theorem and uniform surface estimates of the [companion draft at the cited revision](https://github.com/WillyNilsson/ResearchReplay/tree/44c92dbefc442628ee00cd866a15b6101adaf7ec/gln-research/hodge/phase-order), and [Dell's geometric chamber theorem](https://arxiv.org/abs/2307.00815v4). The classification of general nonreal conditions is confined to surfaces.

Build with `latexmk -pdf boundary.tex` and run `python3 check_boundary.py` from this directory. The script tests the rational-neighbor step on 4,254 coprime pairs and the ruling identities on 12,000 inputs. These tests do not certify the existence arguments or the comparison theorem.

This is unrefereed work with no priority claim. No formal verification is asserted.
