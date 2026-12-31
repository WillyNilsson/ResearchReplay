# Arbitrary strict upper triangles in the Selmer obstruction matrix

Build with `lake build Nilsson.LengthsFull Nilsson.LengthsExtended`. This extends the matrix prescription in Section 8.2 and handles the extra vector of `cor:allpowerssupport` in `research-notes/historical-problems/selmer-patterns/selmer.tex` at revision `2da74a88ff8fc46bc67cbf6aa111aa5d31206035`.

## Joint surjectivity

`Nilsson.Hessian.full_relative` takes any finite family of finite ordered index sets Iₜ and any L ≥ 0. For sufficiently large binary spaces Wₜ and a source of cochain rows for each twist satisfying `First`, Lean selects one independent tuple per twist. Given any

* finite auxiliary bit set B, a linear control map f and switched frames,
* family of Selmer fibers indexed by bits and twists,
* `EntryData` for every strict upper entry with the row signs aligned on the controls,

**every** prescribed set of integer values zₜₖᵢ for k < i is realized modulo 2^(L+2) by one common control f(A). The same tuples work for all z, all B and all these switched families. The target may assign unrelated odd values to earlier columns.

`Nilsson.Weighted.fixed_digit` removes the fixed parity from an entry by subtracting a constant in the weighted polynomial ring. It recovers the binary reduction of the floor of M/2, including odd M. `prescribe` and `full_controls` apply the finite diagonal rank estimate to all strict upper positions together. In `full_relative` Lean first extends the parity changes to alternating forms, then restricts the translated family to allowed directions. These retain the chosen parities. The comparison and rank theorems identify the required mixed differences there.

## Corank targets

`Nilsson.Lengths.final_target` starts with any ordinary paired `Plan` P at depth q, adds c ≤ 1 vectors ordered after all its indices, and keeps their upper entries zero. The prescribed values on the original indices are 2^dᵢ in the mate rows and zero elsewhere. For a Selmer fiber Y on the enlarged coordinates with finite quotient Y.H carrying a perfect alternating pairing into ℚ/ℤ, upper congruences modulo 2^q now imply both

* |ker(Y.π)[2]| = 2^c and
* Y.H ≃ P.Target × P.Target.

The data providing the switched frames, the eliminated entries, the Selmer fibers, their arithmetic interpretation and the pairing on the quotient remain hypotheses. See `SelmerLevels.md` for the passage from triangular congruences to the full quotient.
