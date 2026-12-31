import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CurvedPower

Quantitative telescoping estimates behind the renorming argument
(proof of Theorem `renorm` in `curved.tex`).

The Banach-space background is not formalized. This includes the curved norms,
the tuple norms `\widehat{T^*T}` and Lemma `return`. Instead we isolate the
abstract mechanism. In the paper, `N` plays the role of the original tuple
norm, `‖·‖` is the uniformly convex tuple norm, and `A` is the contraction
`\widehat{T^*T}`. The hypothesis `N (A^k y) ≤ a * N y` replaces
"the scalar norm of `(T^*T)^k` is at most `s`, hence its norm is at most `a`".
The constants `c` and `C` do not depend on the space. The paper uses this to
conclude that nearly returning unit vectors cannot exist uniformly over all
tuple lengths.
-/

namespace CurvedPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Telescoping: for a contractive linear endomorphism, `‖A^k x - x‖ ≤ k ‖A x - x‖`. -/
theorem telescope (A : Module.End ℝ E) (hA : ∀ y, ‖A y‖ ≤ ‖y‖) (x : E) (k : ℕ) :
    ‖(A ^ k) x - x‖ ≤ (k : ℝ) * ‖A x - x‖ := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : (A ^ (n + 1)) x = A ((A ^ n) x) := by
      rw [pow_succ']; rfl
    have h2 : ‖A ((A ^ n) x) - A x‖ ≤ ‖(A ^ n) x - x‖ := by
      rw [← map_sub]; exact hA _
    have h3 : ‖(A ^ (n + 1)) x - x‖ ≤ ‖A ((A ^ n) x) - A x‖ + ‖A x - x‖ := by
      rw [h1]
      calc ‖A ((A ^ n) x) - x‖ = ‖(A ((A ^ n) x) - A x) + (A x - x)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    push_cast
    linarith

/-- Quantitative lower bound via an equivalent norm `N` in which `A^k` has norm `≤ a < 1`. -/
theorem lower_bound (A : Module.End ℝ E) (hA : ∀ y, ‖A y‖ ≤ ‖y‖)
    (N : E → ℝ) (hN : ∀ y z, N (y + z) ≤ N y + N z)
    (c C a : ℝ) (hc : 0 < c) (hC : 0 < C) (ha : a < 1)
    (hlow : ∀ y, c * ‖y‖ ≤ N y) (hup : ∀ y, N y ≤ C * ‖y‖)
    (k : ℕ) (hk : ∀ y, N ((A ^ k) y) ≤ a * N y) (x : E) :
    (1 - a) * c * ‖x‖ ≤ C * k * ‖A x - x‖ := by
  have t := telescope A hA x k
  have h1 : N x ≤ N (x - (A ^ k) x) + N ((A ^ k) x) := by
    have := hN (x - (A ^ k) x) ((A ^ k) x)
    rwa [sub_add_cancel] at this
  have h2 : N (x - (A ^ k) x) ≤ C * ‖(A ^ k) x - x‖ := by
    rw [← norm_sub_rev]; exact hup _
  have h3 := hk x
  have h4 := hlow x
  have h5 : (1 - a) * (c * ‖x‖) ≤ (1 - a) * N x :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : C * ‖(A ^ k) x - x‖ ≤ C * ((k : ℝ) * ‖A x - x‖) :=
    mul_le_mul_of_nonneg_left t hC.le
  have _hc := hc
  linarith

/-- Choice of the power: for `0 ≤ t < 1` and `s > 0` there is `k ≥ 1` with `t^(2k) ≤ s`. -/
theorem exists_pow_two_mul_le (t s : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) (hs : 0 < s) :
    ∃ k : ℕ, 1 ≤ k ∧ t ^ (2 * k) ≤ s := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs h1
  refine ⟨n + 1, by omega, ?_⟩
  have : t ^ (2 * (n + 1)) ≤ t ^ n := pow_le_pow_of_le_one h0 h1.le (by omega)
  linarith

/-- Uniformity over spaces: given fixed constants `c, C, a, k`, there is one `δ > 0`.
For every real normed space `F` and every contraction `A` satisfying the hypotheses,
each unit vector `x` satisfies `δ ≤ ‖A x - x‖`. So nearly returning unit vectors
are impossible, even as the space changes. -/
theorem no_near_return (c C a : ℝ) (hc : 0 < c) (hC : 0 < C) (ha : a < 1)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Module.End ℝ F),
        (∀ y, ‖A y‖ ≤ ‖y‖) → ∀ N : F → ℝ, (∀ y z, N (y + z) ≤ N y + N z) →
        (∀ y, c * ‖y‖ ≤ N y) → (∀ y, N y ≤ C * ‖y‖) →
        (∀ y, N ((A ^ k) y) ≤ a * N y) → ∀ x : F, ‖x‖ = 1 → δ ≤ ‖A x - x‖ := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hCk : 0 < C * (k : ℝ) := mul_pos hC hkpos
  refine ⟨(1 - a) * c / (C * k), div_pos (mul_pos (by linarith) hc) hCk, ?_⟩
  intro F _ _ A hA N hN hlow hup hkN x hx
  have := lower_bound A hA N hN c C a hc hC ha hlow hup k hkN x
  rw [hx] at this
  rw [div_le_iff₀ hCk]
  linarith

end CurvedPower

#print axioms CurvedPower.telescope
#print axioms CurvedPower.lower_bound
#print axioms CurvedPower.exists_pow_two_mul_le
#print axioms CurvedPower.no_near_return
