import Embeddings.Ball
import Mathlib.Tactic.Abel

/-!
# An elementary estimate for adjacent averaging intervals

A vector of size at most k can be displayed in each block numbered from
k through 2k-1, with total mass one. Moving the interval along with its scale
has a Lipschitz bound that does not depend on the block norms.
-/
noncomputable section
open Finset
namespace Coarse

variable {E : Type*} [NormedAddCommGroup E]

def window (k : ℕ) (v : ℕ → E) := ∑ i ∈ range k, v (k+i)

lemma window_eq (k : ℕ) (v : ℕ → E) :
    window k v = (∑ i ∈ range (k+k), v i) - ∑ i ∈ range k, v i := by
  rw [sum_range_add, add_sub_cancel_left, window]

lemma partial_gap {k l : ℕ} (hkl : k ≤ l) {v : ℕ → E} {C : ℝ} (hv : ∀ i, ‖v i‖ ≤ C) :
    ‖(∑ i ∈ range l, v i) - ∑ i ∈ range k, v i‖ ≤ ((l : ℝ) - k) * C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [sum_range_add, add_sub_cancel_left, Nat.cast_add, add_sub_cancel_left]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i _ => hv (k+i))).trans_eq
    (by rw [card_range, nsmul_eq_mul]))

lemma window_gap {k l : ℕ} (hkl : k ≤ l) {v : ℕ → E} {C : ℝ} (hv : ∀ i, ‖v i‖ ≤ C) :
    ‖window l v - window k v‖ ≤ 3 * ((l : ℝ) - k) * C := by
  rw [window_eq, window_eq, sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (partial_gap (add_le_add hkl hkl) hv) (partial_gap hkl hv)).trans_eq
  rw [Nat.cast_add, Nat.cast_add]
  ring

variable [NormedSpace ℝ E]

def average (k : ℕ) (v : ℕ → E) : E := (k : ℝ)⁻¹ • window k v

lemma scaled_average {k : ℕ} (hk : k > 0) (v : ℕ → E) :
    (k : ℝ) • average k v = window k v := by
  rw [average, smul_inv_smul₀ (by positivity : (k : ℝ) ≠ 0)]

lemma average_le {k : ℕ} (hk : k > 0) {v : ℕ → E} {C : ℝ} (hv : ∀ i ≥ k, ‖v i‖ ≤ C) :
    ‖average k v‖ ≤ C := by
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < k)
  rw [← Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ k), ← norm_smul,
    scaled_average hk, window, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ k)]
  exact (norm_sum_le _ _).trans
    ((sum_le_card_nsmul _ _ _ (fun i _ => hv (k+i) (by omega))).trans_eq
      (by rw [card_range, nsmul_eq_mul]))

lemma average_gap {k l : ℕ} (hk : k > 0) (hkl : k ≤ l) {v : ℕ → E}
    (hv : ∀ i, ‖v i‖ ≤ (k : ℝ)) :
    ‖average l v - average k v‖ ≤ 4 * ((l : ℝ) - k) := by
  have hl : l > 0 := hk.trans_le hkl
  have hab : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have he : (l : ℝ) • (average l v - average k v) =
      (window l v - window k v) - ((l : ℝ) - k) • average k v := by
    rw [smul_sub, sub_smul, scaled_average hk, scaled_average hl]
    abel
  have ha := average_le hk (fun i _ => hv i)
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < l)
  have he' : (l : ℝ) * ‖average l v - average k v‖ =
      ‖(window l v - window k v) - ((l : ℝ) - k) • average k v‖ := by
    rw [← he, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [he']
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  apply (add_le_add (window_gap hkl hv)
    (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hab))).trans
  nlinarith [sq_nonneg ((l : ℝ) - k)]

lemma average_sub (k : ℕ) (u v : ℕ → E) :
    average k u - average k v = average k (fun i => u i - v i) := by
  rw [average, average, average, ← smul_sub, window, window, window, sum_sub_distrib]

end Coarse
