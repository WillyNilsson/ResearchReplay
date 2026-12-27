import Cube.Sperner

/-! A quantitative consequence of the central binomial recurrence. -/

namespace Cube.Table

open Finset

noncomputable section

theorem central_bound (m : ℕ) :
    (m+1) * m.centralBinom ^ 2 ≤ (2 ^ (2*m)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (m+2) * (2*(2*m+1))^2 ≤ (m+1)^2 * 16 * (m+1) := by
      nlinarith
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (m+1)^2)
    calc
      _ = (m+2) * ((m+1) * (m+1).centralBinom)^2 := by ring
      _ = (m+2) * (2*(2*m+1))^2 * m.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (m+1)^2 * 16 * (m+1) * m.centralBinom^2 := Nat.mul_le_mul_right _ h
      _ ≤ (m+1)^2 * 16 * (2 ^ (2*m))^2 := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.mul_add 2 m 1, pow_add]; ring

def SmallChance (ρ : ℝ) (m : ℕ) : Prop :=
  (2 * m.centralBinom : ℝ) ≤ ρ * 2 ^ (2*m)

theorem choose_m {ρ : ℝ} (hρ : 0 < ρ) : ∃ m : ℕ, 1 ≤ m ∧ SmallChance ρ m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ρ^2)
  have he := (div_lt_iff₀ (by positivity : 0 < ρ^2)).mp hm
  have hp : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 4 / ρ^2).trans hm
  refine ⟨m, by exact_mod_cast hp, ?_⟩
  have hc : ((m : ℝ)+1) * (m.centralBinom : ℝ)^2 ≤ ((2 : ℝ)^(2*m))^2 := by
    exact_mod_cast central_bound m
  unfold SmallChance
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ = 4 * (m.centralBinom : ℝ)^2 := by ring
    _ ≤ (((m : ℝ)+1) * ρ^2) * (m.centralBinom : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = ρ^2 * (((m : ℝ)+1) * (m.centralBinom : ℝ)^2) := by ring
    _ ≤ ρ^2 * ((2 : ℝ)^(2*m))^2 := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = _ := by rw [mul_pow]

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem chance_large {ρ : ℝ} {m : ℕ} (h : SmallChance ρ m) {z : C → ℝ}
    (hm : 2*m ≤ (supp z).card) :
    ((rows z).card : ℝ) ≤ ρ * (2 : ℝ) ^ Fintype.card C := by
  have hn := hm.trans (card_le_univ (supp z))
  calc
    _ ≤ (2 * m.centralBinom : ℝ) * (2 : ℝ) ^ (Fintype.card C - 2*m) := by
      exact_mod_cast rows_bound hm
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right h (by positivity :
        0 ≤ (2 : ℝ) ^ (Fintype.card C - 2*m))).trans ?_
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hn]

end
end Cube.Table
