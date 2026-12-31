module

public import Nilsson.QuarticCount
public import Nilsson.ShortProduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Local density complementary to eq:goodleading.
Both the affine and infinite linear root are included. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open scoped Classical

def quarticMass (k : Type*) [Field k] : ℚ :=
  (Nat.card (Type13 k) : ℚ) / (Nat.card (Quartics k) : ℚ)

theorem quartic_density (k : Type*) [Field k] [Finite k] :
    quarticMass k = (1 - (Nat.card k : ℚ)⁻¹ ^ 2)^2 / 3 := by
  have hp : 0 < Nat.card k := Nat.card_pos
  have hq : 0 < (Nat.card k : ℚ) := by exact_mod_cast hp
  have hl : Nat.card k ≤ Nat.card k ^ 3 := by
    simpa using Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)
  have he := congrArg (fun x : ℕ => (x : ℚ)) (type13_count k)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hl,Nat.cast_sub hp,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat] at he
  rw [quarticMass,quartics_count,Nat.cast_pow]
  field_simp
  convert he using 1 <;> ring

theorem quartic_le {k : Type*} [Field k] [Finite k] (three : (3 : k) ≠ 0) :
    quarticMass k ≤ rho k := by
  rw [quartic_density,short_density three]
  have h := volume_bounds k
  exact div_le_div_of_nonneg_right (pow_le_of_le_one h.1.le h.2 (by decide)) (by decide)

end Nilsson.Bit
end
