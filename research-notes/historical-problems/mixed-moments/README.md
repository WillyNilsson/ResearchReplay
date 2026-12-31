# Covariances of two-Selmer groups and of class groups with a generator of fixed index

[Paper](mixed.pdf) · [LaTeX](mixed.tex) · [Finite checks](check_mixed.py)

Research draft by Willy Nilsson with substantial AI assistance. No priority claim, external peer review or formal verification. The results depend on our proposed [second-moment proof](../second-moment/) and its [extension over number fields](../selmer-number-fields/).

## Two curves

Take elliptic curves E in the naive height ordering over a fixed number field. For a fixed quadratic twist d, write k and k′ for the two-Selmer sizes of E and its twist. Let ρ be the product over places of the mean reciprocal local norm indices of Section 1.

- The proposed limiting mean of kk′ is **9 + 6ρ**. The correlation is **ρ**.
- The limiting mean number of nonzero common classes is 2ρ. Over the rationals this recovers [Paterson's 2024 calculation](https://arxiv.org/abs/2401.08836).
- For twists ramified at many odd primes, the probability of at least one such class is asymptotic to 2ρ. The relative error decays exponentially. The ordering takes height to infinity first. Theorem 7 uses lower and upper limits for each fixed twist.

Theorem 2 is the structural step. It counts ordered independent classes after relaxing the Kummer conditions at finitely many places. A local singularity condition on at least one of the classes or their sum is important. Sections 2 and 3 explain how a finite calculation with maximal singular spaces recovers exact counts from lower bounds on inner forms.

## Cubic fields

For totally real cubic fields with a chosen generator of index n, let u and w be the sizes of ordinary and narrow two-torsion. Write r for the product of 1/(p+1) over primes dividing n to odd order. In the ordering of Section 5, the proposed limits of the means of u², uw and w² are (15+9r)/8, 3+2r and (21+15r)/4. [Bhargava, Shankar and Swaminathan](https://hexagonmath.org/2612.08564v1) already give the ordinary moment. We use their description of the orbit obstructions. Corollary 6 states the additional inputs for ordering by discriminant.

## Checks

Run `python3 check_mixed.py` with Python 3.10 or later. It checks finite hyperbolic counts, identities for maximal singular spaces, the two probability bounds and the local factors. It cannot verify the asymptotic sieves. Build with `latexmk -pdf mixed.tex`.
