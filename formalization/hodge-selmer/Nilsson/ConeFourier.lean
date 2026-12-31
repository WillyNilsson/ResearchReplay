module

public import Nilsson.ConeCancel
public import Nilsson.BitProbability
import Mathlib.Tactic.Positivity

/-! A q⁻¹ bound, including the ten-entry coordinates of the
quaternary problem. No representation of characters by frequencies
of a specified form is required. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module Finset
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype k] [Fintype ι]

theorem strong_bound (χ : AddChar (Matrix ι ι k) ℂ) (odd : (2 : k) ≠ 0) (h : Frequency χ) :
    (Nat.card k : ℝ) * ‖fourier χ‖ ≤ (Fintype.card (Points k ι) : ℝ) := by
  have hd := Submodule.finrank_lt (proper χ odd h)
  by_cases he : finrank k (radical χ) + 1 = finrank k (ι → k)
  · rw [vanishing χ odd h he,norm_zero,mul_zero]
    positivity
  apply bound_real χ odd _ (by positivity)
  have he' := power_bound χ 2 (by omega)
  exact_mod_cast he'

variable (ψ : AddChar (Bit.Upper → k) ℂ)

def upper (A : Bit.FourMat k) (p : Bit.Upper) := A p.val.1 p.val.2

def lift : AddChar (Bit.FourMat k) ℂ where
  toFun A := ψ (upper A)
  map_zero_eq_one' := ψ.map_zero_eq_one
  map_add_eq_mul' _ _ := ψ.map_add_eq_mul _ _

omit [Fintype k] in
theorem lift_frequency (h : ψ ≠ 1) : Frequency (lift ψ) := by
  by_contra hh
  apply h
  apply AddChar.ext
  intro x
  have he : lift ψ (Bit.entries k x).val = 1 := by
    by_contra hn
    exact hh ⟨_,(Bit.entries k x).property,hn⟩
  have hu : upper (Bit.entries k x).val = x := (Bit.entries k).symm_apply_apply x
  change ψ (upper (Bit.entries k x).val) = 1 at he
  rw [hu] at he
  exact he

abbrev Ten (k : Type*) [Field k] :=
  {x : Bit.Upper → k // (Bit.entries k x).val.rank ≤ 1}

def tenEquiv (k : Type*) [Field k] : Ten k ≃ Points k (Fin 4) :=
  ((Bit.entries k).subtypeEquiv
    (p := fun x => (Bit.entries k x).val.rank ≤ 1)
    (q := fun A => A.val.rank ≤ 1) (fun _ => Iff.rfl)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter Matrix.IsSymm (fun A => A.rank ≤ 1))

theorem cardinality :
    (Fintype.card (Points k ι) : ℝ) = (Fintype.card k : ℝ)^Fintype.card ι := by
  rw [point_count,Fintype.card_fun,Nat.cast_pow]

theorem natural_count : Nat.card (Points k ι) = Fintype.card k ^ Fintype.card ι := by
  rw [Nat.card_eq_fintype_card,point_count,Fintype.card_fun]

theorem reindex_sum {α : Type*} [Fintype α] (e : α ≃ Points k ι)
    (χ : AddChar (Matrix ι ι k) ℂ) : (∑ x, χ (e x).val) = fourier χ :=
  e.sum_comp (fun p => χ p.val)

theorem ten_count (k : Type*) [Field k] [Fintype k] :
    Fintype.card (Ten k) = Fintype.card k ^ 4 := by
  rw [← Nat.card_eq_fintype_card,Nat.card_congr (tenEquiv k),natural_count,Fintype.card_fin]

def coefficient := ∑ x : Ten k, ψ x.val

theorem coefficient_eq : coefficient ψ = fourier (lift ψ) := by
  rw [coefficient,← reindex_sum (tenEquiv k)]
  apply sum_congr rfl
  intro x _
  exact congrArg ψ ((Bit.entries k).symm_apply_apply x.val).symm

theorem zero_frequency (k : Type*) [Field k] [Fintype k] :
    coefficient (1 : AddChar (Bit.Upper → k) ℂ) = (Fintype.card k : ℂ)^4 := by
  simp [coefficient,ten_count]

theorem quaternary_bound (odd : (2 : k) ≠ 0) (h : ψ ≠ 1) :
    (Fintype.card k : ℝ) * ‖coefficient ψ‖ ≤ ‖coefficient (1 : AddChar (Bit.Upper → k) ℂ)‖ := by
  have he := strong_bound (lift ψ) odd (lift_frequency ψ h)
  rw [cardinality,Fintype.card_fin,Nat.card_eq_fintype_card] at he
  rw [zero_frequency,coefficient_eq,norm_pow,Complex.norm_natCast]
  exact he

end Nilsson.Cone
end
