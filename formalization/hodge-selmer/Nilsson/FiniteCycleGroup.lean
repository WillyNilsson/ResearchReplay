module

public import Nilsson.FiniteCycleAnswer

/-! # The finite-group case of the compact moment asymptotic -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Finset Filter Real
open scoped Topology Classical

theorem finite_group {G : Type*} [Fintype G] {b : ℕ} {c : ℕ → ℕ}
    (χ : G → ℝ) (hb : 0 < b) (bound : ∀ g, |χ g| ≤ b) (id : ∃ g, χ g = b)
    (trace : ∀ a : ℕ, (c (2*a):ℝ) = (∑ g, χ g^(2*a))/(Fintype.card G:ℝ)) :
    Leading b c 0 := by
  obtain ⟨x,hx⟩ := id
  let _ : Nonempty G := ⟨x⟩
  let peak := fun g => if |χ g| = b then (1:ℝ) else 0
  have hp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hm : 0 < ∑ g, peak g := by
    refine sum_pos' (fun g _ => ?_) ⟨x,mem_univ _,?_⟩
    · unfold peak; split <;> norm_num
    · simp [peak,hx]
  have hc : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨hb,_,div_pos hm hc,?_⟩
  have he (g : G) : Tendsto (fun n : ℕ => ((χ g/b)^2)^n) atTop (𝓝 (peak g)) := by
    rw [show (χ g / b)^2 = (|χ g| / b)^2 by rw [div_pow,div_pow,sq_abs]]
    rcases (bound g).eq_or_lt with h|h
    · simp only [peak,h,ite_true,div_self hp.ne',one_pow]
      exact tendsto_const_nhds
    simp only [peak,ite_eq_right h.ne]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
      (pow_lt_one₀ (div_nonneg (abs_nonneg _) hp.le) ((div_lt_one hp).mpr h) (by decide))
  have hs := (tendsto_finsetSum univ (fun g _ => he g)).div_const (Fintype.card G:ℝ)
  apply hs.congr'
  filter_upwards with n
  simp only [ratio,Nat.cast_zero,neg_zero,zero_div,rpow_zero,mul_one,trace,
    ← pow_mul,div_pow]
  simp only [div_eq_mul_inv,← sum_mul]
  ring

end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.finite_group
