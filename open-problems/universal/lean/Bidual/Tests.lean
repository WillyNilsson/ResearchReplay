import Bidual.Cut

/-!
# The scalar tests giving the norm

The comparison tests are the differences of two observations of opposite
signs at one coordinate of the input. The variation tests use a Euclidean
unit ball of coefficients. All test estimates are homogeneous.
-/
noncomputable section
open Finset
namespace Bidual

inductive Test where
  | point : Site → Test
  | pair (p q : Site) (index : p.1.i = q.1.i)
      (sign : p.1.pos ≠ q.1.pos) : Test
  | pool (S : Finset Jump) (hs : Good S) (c : Jump → ℝ)
      (hc : ∑ e ∈ S, c e ^ 2 ≤ 1) : Test

instance : TopologicalSpace Test := ⊥
instance : DiscreteTopology Test := ⟨rfl⟩

def read (x : Field) : Test → ℝ
  | .point p => x p
  | .pair p q _ _ => x p - x q
  | .pool S _ c _ => (∑ e ∈ S, c e * e.diff x) / 64

@[simp] lemma read_zero (a : Test) : read 0 a = 0 := by
  cases a <;> simp [read,Jump.diff]

@[simp] lemma read_add (x y : Field) (a : Test) : read (x+y) a = read x a + read y a := by
  cases a <;> simp only [read,Pi.add_apply,Jump.diff_add,mul_add,sum_add_distrib] <;> ring

@[simp] lemma read_sub (x y : Field) (a : Test) : read (x-y) a = read x a - read y a := by
  cases a <;> simp only [read,Pi.sub_apply,Jump.diff_sub,mul_sub,sum_sub_distrib] <;> ring

@[simp] lemma read_smul (x : Field) (r : ℝ) (a : Test) :
    read (r • x) a = r * read x a := by
  cases a with
  | point => rfl
  | pair => simp [read,mul_sub]
  | pool S h c hc =>
    simp only [read,Jump.diff_smul]
    conv_lhs => arg 1; arg 2; ext e; rw [mul_left_comm]
    rw [← mul_sum, mul_div_assoc]

lemma pool_bound {x : Field} {u : ℝ} (h : Bound x u)
    {S : Finset Jump} (hs : Good S) {c : Jump → ℝ}
    (hc : ∑ e ∈ S, c e ^ 2 ≤ 1) :
    |∑ e ∈ S, c e * e.diff x| ≤ Real.sqrt u := by
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h.nonneg]
  apply (sum_mul_sq_le_sq_mul_sq S c (fun e => e.diff x)).trans
  exact (mul_le_of_le_one_left (energy_nonneg _ _) hc).trans (h S hs)

lemma read_bound {x : Field} {u : ℝ} (h : Bound x u) (hv : Valid x) (a : Test) :
    |read x a| ≤ 2 * Real.sqrt u := by
  have hp (p : Site) : |x p| ≤ Real.sqrt u :=
    abs_le_of_sq_le_sq (by rw [Real.sq_sqrt h.nonneg]; exact h.point hv _) (Real.sqrt_nonneg _)
  cases a with
  | point p => simpa [read] using (hp p).trans (by linarith [Real.sqrt_nonneg u] :
      Real.sqrt u ≤ 2 * Real.sqrt u)
  | pair p q _ _ =>
    rw [read]
    exact (abs_sub _ _).trans (by linarith [hp p,hp q])
  | pool S hs c hc =>
    rw [read,abs_div,abs_of_pos (show (0:ℝ) < 64 by norm_num)]
    linarith [pool_bound h hs hc,Real.sqrt_nonneg u]

lemma bound_of_read {x : Field} {b : ℝ} (h : ∀ a, |read x a| ≤ b) :
    Bound x ((64*b)^2) := by
  intro S hs
  by_cases hn : energy x S = 0
  · rw [hn]; exact sq_nonneg _
  let u := Real.sqrt (energy x S)
  have hu : 0 < u := Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nonneg _ _) (Ne.symm hn))
  have hsqu : u^2 = energy x S := Real.sq_sqrt (energy_nonneg x S)
  let c : Jump → ℝ := fun e => e.diff x / u
  have hc : ∑ e ∈ S, c e ^ 2 ≤ 1 := by
    simp only [c,div_pow]
    simp only [div_eq_mul_inv,← sum_mul]
    change energy x S * (u^2)⁻¹ ≤ 1
    rw [hsqu, mul_inv_cancel₀ hn]
  have hv : ∑ e ∈ S, c e * e.diff x = u := by
    simp only [c,div_mul_eq_mul_div,← sq]
    simp only [div_eq_mul_inv,← sum_mul]
    change energy x S * u⁻¹ = u
    rw [← hsqu]
    field_simp
  have hh := h (.pool S hs c hc)
  rw [read,hv,abs_of_pos (by positivity)] at hh
  rw [← hsqu]
  exact pow_le_pow_left₀ hu.le (by linarith) _

end Bidual

