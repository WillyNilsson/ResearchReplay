module

public import Mathlib.Algebra.Group.ForwardDiff

/-! # Mixed differences of integer-valued phases -/
@[expose] public section

namespace Nilsson.Digits

open scoped fwdDiff

variable {E : Type*} [AddCommGroup E]

/-- Successively take differences along an ordered tuple of increments. -/
def cube (F : E → ℤ) : (n : ℕ) → (Fin n → E) → E → ℤ
  | 0, _ => F
  | n+1, v => cube (Δ_[v 0] F) n (Fin.tail v)

@[simp] theorem cube_zero (F : E → ℤ) (v : Fin 0 → E) : cube F 0 v = F := rfl

@[simp] theorem cube_succ (F : E → ℤ) (n : ℕ) (v : Fin (n+1) → E) :
    cube F (n+1) v = cube (Δ_[v 0] F) n (Fin.tail v) := rfl

end Nilsson.Digits
