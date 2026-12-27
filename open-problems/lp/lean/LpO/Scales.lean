import LpO.Local
import LpO.Hat

/-!
# Choosing the number of axes and the two length parameters
We optimize the free scale d to obtain the threshold 4 - 4 / q.
-/
noncomputable section
namespace LpO

theorem large_power {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∃ n : ℕ, 0 < n ∧ C < (n:ℝ)^r := by
  let c := max 0 C
  have hc : 0 ≤ c := le_max_left _ _
  obtain ⟨n,hn⟩ := exists_nat_gt (c^r⁻¹)
  have he := Real.rpow_lt_rpow (Real.rpow_nonneg hc _) hn hr
  rw [← Real.rpow_mul hc,inv_mul_cancel₀ hr.ne',Real.rpow_one] at he
  have hh : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  exact ⟨n,by exact_mod_cast hh,(le_max_right _ _).trans_lt he⟩

theorem source_gt_two {p q : ℝ} (hq : 2 ≤ q) (h : 4 - 4/q < p) : 2 < p := by
  have he : 4/q ≤ 2 := (div_le_iff₀ (by linarith : 0 < q)).mpr (by linarith)
  linarith

theorem diagonal_gain {p : ℝ} (hp : 2 < p) : 4 - 4/p < p := by
  rw [sub_lt_comm,lt_div_iff₀ (by linarith : 0 < p)]
  nlinarith [sq_pos_of_pos (by linarith : 0 < p-2)]

theorem smaller {p q A B n : ℝ} (hq : 2 ≤ q) (hB : 0 < B) (hn : 1 ≤ n)
    (h₁ : 2^q * (3*B)^2 * factor q * (3*B^2*A+1+A) < n^(p-(4-4/q))) :
    2^q * (3*(B*n))^2 * factor q *
      ((3*(B*n)^2*A+1) / (n^(2/q))^2 + (n^(2/q))^(q-2)*A) < n^p := by
  have hn' : 0 < n := by linarith
  have hq' : 0 < q := by linarith
  have hf := factor_pos hq
  have he : (n^(2/q))^2 = n^(4/q) := by
    rw [← Real.rpow_mul_natCast hn'.le]
    congr 1
    push_cast
    ring
  have he' : (n^(2/q))^(q-2) = n^2/n^(4/q) := by
    rw [← Real.rpow_mul hn'.le,← Real.rpow_two,← Real.rpow_sub hn']
    congr 1
    field_simp
    ring
  have hh : n^2*n^2/n^(4/q) = n^(4-4/q) := by
    rw [Real.rpow_sub hn',show n^2*n^2 = n^4 by ring,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [he,he']
  calc
    _ ≤ 2^q * (3*(B*n))^2 * factor q *
        ((3*(B*n)^2*A+n^2) / n^(4/q) + (n^2/n^(4/q))*A) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add_left
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    _ = (2^q * (3*B)^2 * factor q * (3*B^2*A+1+A)) * (n^2*n^2/n^(4/q)) := by ring
    _ < n^(p-(4-4/q)) * n^(4-4/q) := by
      rw [hh]
      exact mul_lt_mul_of_pos_right h₁ (by positivity)
    _ = _ := by rw [← Real.rpow_add hn',sub_add_cancel]

theorem choose_scales {p q : ℝ} (hq : 2 ≤ q) (h : 4-4/q < p)
    (C : ℝ) (B : ℕ) (hB : 0 < B) :
    ∃ (k n m : ℕ) (d : ℝ), 0 < k ∧ 0 < n ∧ 0 < m ∧ 0 < d ∧ (m:ℝ)/n = B ∧
      (k:ℝ) ≤ 2*(n:ℝ)^p ∧
      2^q * ((↑(3*m):ℝ))^2 * factor q *
      ((width m * C^q+1) / d^2 + d^(q-2)*C^q) < (k : ℝ) := by
  obtain ⟨n,hn,h₁⟩ := large_power (sub_pos.mpr h)
    (2^q * (3*(B:ℝ))^2 * factor q * (3*(B:ℝ)^2*C^q+1+C^q))
  have hp := source_gt_two hq h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have ha := Real.one_le_rpow hn' (by linarith : 0 ≤ p)
  let k := ⌈(n:ℝ)^p⌉₊
  have he : (n:ℝ)^p ≤ (k:ℝ) := Nat.le_ceil _
  refine ⟨k,n,B*n,(n:ℝ)^(2/q),Nat.ceil_pos.mpr (by linarith),hn,Nat.mul_pos hB hn,
    by positivity,?_,?_,?_⟩
  · rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  · have hh : (k:ℝ) < (n:ℝ)^p + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  · apply lt_of_lt_of_le _ he
    unfold width
    push_cast
    exact smaller hq (A := C^q) (B := B) (by positivity) hn' h₁

end LpO
