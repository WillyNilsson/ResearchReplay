# Curvature of Banach spaces

Public research drafts by Willy Nilsson with substantial OpenAI ChatGPT and Codex assistance. These are candidate proofs. AI checks and finite computations do not supply peer review, formal verification or a priority claim.

- [From curvature at one scale to full curvature](curvature.pdf) proposes an affirmative answer to [Pisier's Problem 2.2](https://arxiv.org/pdf/0802.0476#page=14).
- [Arbitrarily slow decay of the curvature modulus](slow.pdf) proposes a negative answer to Problem 2.3. Section 6 uses the first paper for the renorming step. [Hamad, Corollary 6.2](https://hexagonmath.org/pdf/2612.02179v2#page=9) already addresses both parts of Problem 2.4. The example here separates full from uniform curvature.

Run `sh build.sh` with pdflatex on PATH. Run `python3 check.py` and `python3 check_slow.py` for selected finite matrix and incidence checks. The existence proofs use compactness and are outside the scope of these tests.

## Further candidate results

[Prescribing the curvature modulus](profiles.pdf) builds on the two drafts above. It gives matching estimates up to constants for a class of rates, incomparability under subquotients, and a single space with all intermediate limits under equivalent uniformly convex fully curved norms. The exponent restriction in Theorem 1 is sufficient. Its optimality is unknown here. Run `python3 check_profiles.py` for exact small signed-incidence and Fourier checks.
