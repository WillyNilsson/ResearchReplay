module

public import Nilsson.ShortTranslation
public import Nilsson.BitQuartic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Additive probabilities for short coefficients and second matrices,
including the exact factor lost at each selected place. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Matrix
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

def rho (k : Type*) [Field k] : ℚ :=
  (Nat.card (GoodShort k) : ℚ) / (Nat.card (k × k) : ℚ)

def tau (A : Matrix ι ι k) : ℚ :=
  (Nat.card {D // matrixTest A D} : ℚ) / (Nat.card {D : Matrix ι ι k // D.IsSymm} : ℚ)

variable [Finite k]

theorem short_density (three : (3 : k) ≠ 0) :
    rho k = (1 - (Nat.card k : ℚ)⁻¹ ^ 2) / 3 := by
  have hp : 0 < Nat.card k := Nat.card_pos
  have hq : 0 < (Nat.card k : ℚ) := by exact_mod_cast hp
  have hl : 1 ≤ Nat.card k ^ 2 := Nat.one_le_pow _ _ hp
  have he := congrArg (fun x : ℕ => (x : ℚ)) (short_count three)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hl,Nat.cast_one,Nat.cast_ofNat] at he
  rw [rho,Nat.card_prod,Nat.cast_mul]
  field_simp
  convert he using 1 ; ring

theorem volume_bounds (k : Type*) [Field k] [Finite k] :
    0 < 1 - (Nat.card k : ℚ)⁻¹ ^ 2 ∧ 1 - (Nat.card k : ℚ)⁻¹ ^ 2 ≤ 1 := by
  let := Fintype.ofFinite k
  have h : 1 < (Nat.card k : ℚ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.one_lt_card (α := k))
  have hi := inv_lt_one_of_one_lt₀ h
  exact ⟨sub_pos.mpr (pow_lt_one₀ (by positivity) hi (by decide)),sub_le_self _ (sq_nonneg _)⟩

theorem rho_pos (three : (3 : k) ≠ 0) : 0 < rho k := by
  rw [short_density three]
  exact div_pos (volume_bounds k).1 (by decide)

variable (odd : (2 : k) ≠ 0) (three : (3 : k) ≠ 0) (A : Matrix ι ι k)
    (size : Fintype.card ι = 4) (sym : A.IsSymm) (nz : A.det ≠ 0) (sq : IsSquare A.det)
include odd three size sym nz sq

theorem exact_ratio :
    tau A / rho k = (1 - (Nat.card k : ℚ)⁻¹ ^ 2)^2 / 2 := by
  rw [tau,quartic odd A size sym nz sq,short_density three]
  have h := (volume_bounds k).1
  field_simp
  ring

theorem ratio_le : tau A / rho k ≤ 1 / 2 := by
  rw [exact_ratio odd three A size sym nz sq]
  exact div_le_div_of_nonneg_right
    (pow_le_one₀ (volume_bounds k).1.le (volume_bounds k).2) (by decide)

end Nilsson.Bit
end
