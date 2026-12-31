# Deleting coordinates after fixed equations

The motivating case is a binary matrix. The following Lean statements in `Nilsson/Deletion.lean` allow any field `𝕜`. Take finite row and column index types `ι`, `κ` with decidable equality on `κ`, and `M : Matrix ι κ 𝕜`. For `c : ι → 𝕜`, the support `S(c)` is `Function.support (c ᵥ* M)`. A nontrivial row combination means `c ≠ 0`, even when `c ᵥ* M` vanishes. For a finite set `D` of columns, `Nilsson.deleteCols M D` keeps exactly the columns indexed by `{j // j ∉ D}`.

| Lean declaration | Quantifiers and result |
| --- | --- |
| `Nilsson.delete_rank_iff M D` | Full row rank after deleting precisely `D` is equivalent to `S(c) ⊈ D` for every nonzero `c`. |
| `Nilsson.delete_rank_of_support M D` | If `D.card < S(c).ncard` for every nonzero `c`, the remaining rank is `Fintype.card ι`. |
| `Nilsson.all_deletions_iff M d` | For an arbitrary natural number `d`, full row rank for every `D` of size at most `d` is equivalent to `d < S(c).ncard` for every nonzero `c`. |
| `Nilsson.solve_with_prescribed M D` | Under the strict support bound for `D`, for every `b : ι → 𝕜` and every `a : D → 𝕜`, there exists `x : κ → 𝕜` with `M *ᵥ x = b` and `x j.val = a j` for all `j : D`. |
| `Nilsson.count_with_prescribed M D` | Under the same bound and `Finite 𝕜`, for every such `b` and `a` the number of these solutions is `(Nat.card 𝕜) ^ (Fintype.card κ - (Fintype.card ι + D.card))`. |

A relation after deletion amounts to a row combination supported entirely in the deleted columns. For necessity in the threshold theorem, delete the support of an offending combination. To lift prescribed values, subtract their contribution to the equation, use surjectivity on the remaining columns and combine both parts of the solution. To count lifts, apply rank-nullity to the surjective joint map sending a vector to its image and its restriction to `D`. Mathlib identifies each fiber with the kernel and computes its cardinality. Thus a uniform solution to fixed equations has a uniform tuple on the designated coordinates under the stated support bound. An application to a particular arithmetic matrix still requires proving that bound.
