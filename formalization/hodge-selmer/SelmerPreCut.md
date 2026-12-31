# Selecting the common section before the first switches

The target is the start of §§6–7 and its use in §8 of `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`. Build with `lake build Nilsson.PreCutSites`. The namespace is `Nilsson.Hessian`.

## Main implication

`joint_bits` proves `BitSuccess P` for the same plans as [SelmerRelative.md](SelmerRelative.md), assuming `Digits.TensorInverse` if q > 2. `four_bits` treats all plans killed by four without this assumption. These begin with the common bit set and pre-switch arithmetic models, before a linear section or normalized comparison sources have been chosen.

The new pre-switch data `PreCut` for each twist consist of the following.

* The old binary differential D, the full kernel represented by w, and row tests. An integral operator on the bits has a signed expansion. Reducing the fixed operator and the variable coefficients gives D and the prescribed coefficient blocks. Zero-reduction elements of the domain are doubles, and equality after multiplying by four in the target implies equal reductions. The old representatives have integral lifts with even differential at zero.
* For every bit assignment, `OldPair` supplies the group, the two-torsion coordinates, a perfect pairing modulo a 2-divisible kernel with divisible codomain, an injective bit embedding and the first alternating matrix that records this pairing. Realization at four takes an actual half of a base class to a cochain reducing to its old representative with differential divisible by four. Evaluation at two computes the pairing using the fixed tests on the differential divided by two.
* For a given set of bit assignments, `PreCut.Spans` requires that the joint tuples of first matrices minus those at zero span the product of alternating spaces. The assignments may, for example, be the individual coordinate vectors. This is the arithmetic availability input from the use of `prop:translate`. It only concerns first pairings.

The threshold is chosen before the bit set or the pre-switch data. Lean constructs a common linear section f on all controls, then selects the tuples and places under the localization hypotheses of [SelmerRelative.md](SelmerRelative.md). For the post-switch signed family it is enough that each sign character is the same as the corresponding character of the original bit family. For all compatible `Sites`, fibers and entries, one control A realizes every plan at f(A).

## Proof

1. `OldPair.half` uses `Selmer.PerfectMod.orthogonal` to obtain halves of radical vectors. `PreCut.differential` computes the difference of the first matrices by testing the signed coefficient on a common integral lift. Thus these differences give the linear map `PreCut.change`, including for assignments outside the specified spanning set.
2. `PreCut.section_exists` constructs the common section from the span hypothesis. `PreCut.offset_zero` derives a single starting assignment at which all the first pairings vanish.
3. `PreCut.solve` takes any direction annihilating the tested input. At the translated zero pairing and at its translate by that direction, the input has an actual half by duality. The corresponding four-lifts have the same reduction, so their difference is twice a cochain. The integral operator difference and the two edge equations prove the required linearized solvability. This gives the field `Source.liftable`. In `PreCut.first` the right-inverse identity gives the full first-variation identity from the same tests.
4. `from_sites` feeds the constructed section and sources into `SiteSuccess`. No old linearized solvability or arbitrary first-variation formula is assumed by `joint_bits`.

The duality, lift realization, signed operators and identification of the fixed tests remain arithmetic input, along with spanning of the observed first variations, the supplies of places and the local and post-switch compatibility hypotheses. The number-theoretic construction and counting of actual curves are not proved here.
