module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Exact finite count for maximal rank

Use coordinates to count independent columns or independent rows according to
the smaller dimension. The independent-tuple product is Mathlib's
`card_linearIndependent`.
-/

public section

namespace Nilsson

open Matrix Module

variable (𝕜 : Type*) (V : Type*) (W : Type*)
    [Field 𝕜] [Finite 𝕜] [AddCommGroup V] [Module 𝕜 V] [Finite V]
    [AddCommGroup W] [Module 𝕜 W] [Finite W]

omit [Finite 𝕜] in
/-- Number of linear maps in terms of dimensions. -/
theorem uniform_map_count :
    Nat.card (V →ₗ[𝕜] W) = Nat.card 𝕜 ^ (finrank 𝕜 V * finrank 𝕜 W) := by
  rw [Nat.card_congr (LinearMap.toMatrix (finBasis 𝕜 V) (finBasis 𝕜 W)).toEquiv,
    Matrix.card_matrix, Nat.card_fin, Nat.card_fin]

private theorem tuple_count {m n : ℕ} (hmn : m ≤ n) :
    Nat.card {s : Fin m → Fin n → 𝕜 // LinearIndependent 𝕜 s} =
      ∏ i : Fin m, (Nat.card 𝕜 ^ n - Nat.card 𝕜 ^ i.val) := by
  let := Fintype.ofFinite 𝕜
  have h : m ≤ finrank 𝕜 (Fin n → 𝕜) := by simpa [Module.finrank_pi] using hmn
  simpa only [Module.finrank_pi, Fintype.card_fin, Nat.card_eq_fintype_card] using
    (card_linearIndependent h)

private theorem full_matrix_count (m n : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin m) 𝕜 // A.rank = min m n} =
      ∏ i : Fin (min m n), (Nat.card 𝕜 ^ max m n - Nat.card 𝕜 ^ i.val) := by
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h, ← tuple_count 𝕜 h]
    apply Nat.card_congr
    refine (Matrix.colEquiv (Fin n) (Fin m) 𝕜).subtypeEquiv ?_
    intro A
    rw [Matrix.rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span,
      Fintype.card_fin]
    exact eq_comm
  · rw [min_eq_right h, max_eq_left h, ← tuple_count 𝕜 h]
    apply Nat.card_congr
    refine (Matrix.rowEquiv (Fin n) (Fin m) 𝕜).subtypeEquiv ?_
    intro A
    rw [Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span,
      Fintype.card_fin]
    exact eq_comm

/-- Exact number of maximal-rank maps between arbitrary finite vector spaces
over a finite field, allowing either space to be zero. -/
theorem uniform_rank_exact :
    Nat.card {f : V →ₗ[𝕜] W // finrank 𝕜 (LinearMap.range f) =
      min (finrank 𝕜 V) (finrank 𝕜 W)} =
      ∏ i : Fin (min (finrank 𝕜 V) (finrank 𝕜 W)),
        (Nat.card 𝕜 ^ max (finrank 𝕜 V) (finrank 𝕜 W) - Nat.card 𝕜 ^ i.val) := by
  rw [← full_matrix_count]
  apply Nat.card_congr
  symm
  refine (Matrix.toLin (finBasis 𝕜 V) (finBasis 𝕜 W)).toEquiv.subtypeEquiv ?_
  intro A
  rw [Matrix.rank_eq_finrank_range_toLin A (finBasis 𝕜 W) (finBasis 𝕜 V)]
  rfl

end Nilsson
