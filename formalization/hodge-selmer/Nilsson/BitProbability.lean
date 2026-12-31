module

public import Nilsson.BitDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Additive density on the ten independent matrix entries. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Matrix
open scoped Classical

abbrev FourMat (k : Type*) := Matrix (Fin 4) (Fin 4) k
abbrev Upper := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}

def entries (k : Type*) : (Upper → k) ≃ {D : FourMat k // D.IsSymm} where
  toFun x := ⟨Matrix.of fun i j => x ⟨(min i j,max i j),min_le_max⟩,by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [Matrix.of_apply,min_comm j i,max_comm j i]⟩
  invFun D p := D.val p.val.1 p.val.2
  left_inv x := by
    funext p
    rcases p with ⟨⟨i,j⟩,h⟩
    change x ⟨(min i j,max i j),_⟩ = _
    apply congrArg x
    exact Subtype.ext (Prod.ext (min_eq_left h) (max_eq_right h))
  right_inv D := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change D.val (min i j) (max i j) = D.val i j
    rcases le_total i j with hij|hji
    · rw [min_eq_left hij,max_eq_right hij]
    rw [min_eq_right hji,max_eq_left hji]
    exact (Matrix.IsSymm.ext_iff.mp D.property) i j

theorem symmetric_count (k : Type*) :
    Nat.card {D : FourMat k // D.IsSymm} = Nat.card k ^ 10 := by
  have hc : Nat.card Upper = 10 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [← Nat.card_congr (entries k),Nat.card_fun,hc]

variable {k : Type*} [Field k] [Finite k]

theorem bitdensity (odd : (2 : k) ≠ 0) (A : FourMat k) (S : (Fin 4 → k) ≃ₗ[k] Split.V k)
    (hs : ∀ x y, x ⬝ᵥ (A *ᵥ y) = Split.pair (S x) (S y)) :
    (Nat.card {D // matrixTest A D} : ℚ) / (Nat.card {D : FourMat k // D.IsSymm} : ℚ) =
      (1 - (Nat.card k : ℚ)⁻¹ ^ 2)^3 / 6 := by
  have h := matrix_count A S hs odd
  have hp : 0 < Nat.card k := Nat.card_pos
  have hq : 0 < (Nat.card k : ℚ) := by exact_mod_cast hp
  have hl : 1 ≤ Nat.card k ^ 2 := Nat.one_le_pow _ _ hp
  have he := congrArg (fun x : ℕ => (x : ℚ)) h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hl,Nat.cast_one,Nat.cast_ofNat] at he
  rw [symmetric_count,Nat.cast_pow]
  field_simp
  convert he using 1 ; ring

end Nilsson.Bit
end
