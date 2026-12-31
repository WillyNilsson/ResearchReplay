module

public import Nilsson.OrbitSum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity

/-! The number of primes is chosen before the allowable error, which
may depend on their entire list. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase

theorem many_places (L C c : ℚ) (hc : 0 < c) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → L*C*(1/2)^m ≤ c/4 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (L*C / (c/4))
  refine ⟨n,fun m hm => ?_⟩
  have he : (n : ℚ) ≤ (2 : ℚ)^m := by exact_mod_cast hm.trans m.lt_two_pow_self.le
  have h := (div_le_iff₀ (by positivity : 0 < c/4)).mp (hn.le.trans he)
  rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity),mul_comm (c/4)]
  exact h

theorem allowable_error {P : Type*} [Fintype P]
    {k : P → Type*} [∀ p, Field (k p)] [∀ p, Finite (k p)]
    (three : ∀ p, (3 : k p) ≠ 0)
    (L c : ℚ) (hL : 0 < L) (hc : 0 < c) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ δ : ℚ, δ ≤ ε → L*δ ≤ c/4 * Bit.shortMass k := by
  have hρ := shortMass_pos three
  refine ⟨(c/4 * Bit.shortMass k) / L,by positivity,fun δ hδ => ?_⟩
  rw [mul_comm L]
  exact (le_div_iff₀ hL).mp hδ

end Nilsson.ShaBase
end
