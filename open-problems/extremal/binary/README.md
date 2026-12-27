# The invasion process from balanced binary colors

Prepared for Willy Nilsson with AI assistance. We make no claim of priority. Literature searches are incomplete.

[Read the paper](invasion.pdf) or open its [standalone TeX source](invasion.tex). The [literature note](literature.md) explains the scope of the extremal question and the overlap with the companion [diversity-time paper](../extremal.pdf).

At each step a uniform parent transmits its bit to a uniform neighbor. The expected consensus time, maximized over connected simple undirected graphs on N vertices, is asymptotic to **N³/32** in units of N steps. For all sufficiently large N, only the balanced double star attains the maximum up to isomorphism. The proof gives no explicit threshold. The conclusion about the optimizing graph can fail at small N. The exact calculation in [small.txt](small.txt) gives the single star as the unique maximizer for N = 4, 5 and 6.

Theorems 1 and 2 use the 2014 initialization of Iwamasa and Masuda. It is uniform over assignments with floor(N/2) zeros. Theorem 21 extends the optimizer result to exchangeable initial colors whenever the limiting lower bound on the chance that two given sites differ is at least 1/2. For instance, assigning each site an independent fair bit gives the same leading term and eventual optimizer.

## Proof map

- Sections 2–4 concentrate the upper bound on edges of substantial electrical resistance. A cubic function of the ancestor label masses bounds the averaged current of the bits.
- Section 5 adds a binary entropy estimate. The transfer current is a mean over spanning trees, allowing a separate lower bound for the entropy loss from each crossed edge. The proof uses integrated estimates even at vertices with vanishing limiting mass.
- Sections 6–8 reduce the leading constant to exact polynomial and interval calculations. Both verifiers below are part of the proof.
- Sections 9–12 show asymptotic rigidity and resolve the exact optimizer. Formula (43) separates the two-ancestor contribution from the additional time when more ancestors survive. Two independent pure death chains give the second coefficient in Theorem 2.
- Section 13 passes from balanced bits to random initial partitions by sampling with replacement and comparing monochromatic probabilities.

## Reproducing the checks

These commands build the PDF and run the two exact verifiers. Python uses its standard library. The C++ verifier requires a compiler with signed 128-bit integer support, for instance GCC on x86-64.

~~~
pdflatex -halt-on-error invasion.tex
pdflatex -halt-on-error invasion.tex
pdflatex -halt-on-error invasion.tex
python3 bernstein.py
g++ -std=c++20 -O3 checker.cpp -o checker
./checker
~~~

Compare the outputs with [bernstein.txt](bernstein.txt) and [intervals.txt](intervals.txt). A run with undefined-behavior checks enabled completed in about a minute. Floating point in the verifier serves only failure diagnostics.

The independent diagnostics below do not enter the proof.

~~~
python3 small.py
g++ -std=c++17 -O3 starcheck.cpp -o starcheck
./starcheck 2048
~~~

[small.py](small.py) computes the forward bit chain and the backward coalescent over the rationals. It checks (43) on connected simple graphs through six vertices up to isomorphism, and on three larger double stars. [starcheck.cpp](starcheck.cpp) adapts the compressed chain in the companion paper to a binary reward. The [numerical results](stars.csv) show the observed coefficient approaching the independent pure-death-chain prediction. Moving one vertex away from balance costs about n/2 for even orders and n for odd orders, where n = N/2.

This manuscript has not been externally peer-reviewed or formally verified.
