# Loewy’s Fourier critical points and conjugate roots

[Read the paper](loewy.pdf) · [LaTeX source](loewy.tex) · [Check Gauss’s quintic](quintic.py)

When the sign variation in a real polynomial and its successive derivatives drops by two more than the real roots explain, mark that point on the real axis. Suppose every such excess is two. There are then as many marks as conjugate pairs of nonreal roots.

Gauss [discussed a possible correspondence](https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN236018647:00000137/full/1400,/0/default.jpg) in letters to Schumacher and [expressed doubt in June 1836](https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN236018647:00000138/full/1400,/0/default.jpg). In 1917 Alfred Loewy [asked for a correspondence free of arbitrariness](https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN236018647:00000140/full/1400,/0/default.jpg) under the excess-two hypothesis. He left the meaning of that phrase open.

## Two precise answers

* A geometric rule exists. Follow the roots and the ordered marks along the polynomial heat equation. Each matched pair of paths starts at the same real collision. The rule respects real affine changes of variable. The common-origin and ordering requirements force the assignment on a dense open set. The paper specifies how to resolve exceptional ties.
* A continuous rule on the entire simple-root, simple-mark locus exists exactly through degree four. In every higher degree, all braids of the conjugate pairs can occur with the marks held fixed and only two real coefficients varying. This also applies when two or more pairs and any allowable number of real roots are prescribed.

The paper treats Loewy’s definition from the full derivative list. The term *Fourier critical point* also occurs in work on zeros of the derivative of the logarithmic derivative. Section 1 explains the distinction.

## A reproducible example

Section 4.1 starts with [Gauss’s own quintic](https://gdz.sub.uni-goettingen.de/iiif/image/gdz:PPN236018647:00000136/full/980,/0/default.jpg). A loop of small changes to its constant and linear terms keeps both marks fixed at approximately 0.613512 and 0.8. The polynomial returns to its starting value, with its two upper roots exchanged.

Run `python3 quintic.py` for exact rational bounds in the disk argument and a numerical replay. The disk argument in the paper proves the exchange for the continuous path. The sampled roots are illustrative. To build the paper run `latexmk -pdf loewy.tex`.

Research draft by Willy Nilsson with substantial AI assistance. No priority claim, independent peer review or formal verification.
