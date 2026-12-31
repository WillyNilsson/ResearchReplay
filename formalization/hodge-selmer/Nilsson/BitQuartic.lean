module

public import Nilsson.BitProbability
public import Nilsson.SplitClassification
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A coordinate-free version of the density with explicit determinant
and symmetry hypotheses on the first matrix. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Matrix
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem symmetric_count_of_card (k : Type*) (size : Fintype.card ι = 4) :
    Nat.card {D : Matrix ι ι k // D.IsSymm} = Nat.card k ^ 10 := by
  let e := Fintype.equivFinOfCardEq size
  have he (D : Matrix ι ι k) : D.IsSymm ↔ (reindex e e D).IsSymm := by
    change Dᵀ = D ↔ reindex e e Dᵀ = reindex e e D
    exact (reindex e e).injective.eq_iff.symm
  let f := (reindex e e).subtypeEquiv (p := Matrix.IsSymm) (q := Matrix.IsSymm) he
  rw [Nat.card_congr f,symmetric_count]

theorem quartic [Finite k] (odd : (2 : k) ≠ 0) (A : Matrix ι ι k)
    (size : Fintype.card ι = 4) (sym : A.IsSymm) (nz : A.det ≠ 0) (sq : IsSquare A.det) :
    (Nat.card {D // matrixTest A D} : ℚ) / (Nat.card {D : Matrix ι ι k // D.IsSymm} : ℚ) =
      (1 - (Nat.card k : ℚ)⁻¹ ^ 2)^3 / 6 := by
  obtain ⟨S,hs⟩ := Split.classification odd A size sym nz sq
  have h := matrix_count A S hs odd
  have hp : 0 < Nat.card k := Nat.card_pos
  have hq : 0 < (Nat.card k : ℚ) := by exact_mod_cast hp
  have hl : 1 ≤ Nat.card k ^ 2 := Nat.one_le_pow _ _ hp
  have he := congrArg (fun x : ℕ => (x : ℚ)) h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hl,Nat.cast_one,Nat.cast_ofNat] at he
  rw [symmetric_count_of_card _ size,Nat.cast_pow]
  field_simp
  convert he using 1 ; ring

end Nilsson.Bit
end
