import LpO.Basic

/-!
# A trapezoidal window and its translates
The flat portion gives a convenient lower bound without evaluating
any power sums. Adjacent shifts change each coefficient by at most
1 / (m n), uniformly over all positions.
-/
noncomputable section
open Finset
namespace LpO

def hat (w r : ℝ) := max 0 (min w (min r (3*w-r)))

theorem hat_one {w r : ℝ} (hw : 0 ≤ w) (h₁ : w ≤ r) (h₂ : r ≤ 2*w) :
    hat w r = w := by
  rw [hat,min_eq_left (le_min h₁ (by linarith)),max_eq_right hw]

theorem hat_zero {w r : ℝ} (h : r ≤ 0 ∨ 3*w ≤ r) : hat w r = 0 := by
  apply max_eq_left
  apply (min_le_right _ _).trans
  rcases h with hh|hh
  · exact (min_le_left _ _).trans hh
  · exact (min_le_right _ _).trans (sub_nonpos.mpr hh)

theorem hat_move {w r s t : ℝ} (h : |r-s| ≤ t) : |hat w r - hat w s| ≤ t := by
  have ht := (abs_nonneg _).trans h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have he {a b : ℝ} (h₁ : a-b ≤ t) (h₂ : -(a-b) ≤ t) : hat w a - hat w b ≤ t := by
    refine sub_le_iff_le_add.mpr (max_le (by unfold hat; linarith [le_max_left 0 (min w
      (min b (3*w-b)))]) ?_)
    apply le_trans _ (add_le_add_right (le_max_right 0 (min w (min b (3*w-b)))) t)
    rw [add_min,add_min]
    refine le_min (le_trans (min_le_left _ _) (by linarith)) ?_
    apply (min_le_right _ _).trans
    exact le_min (le_trans (min_le_left _ _) (by linarith))
      (le_trans (min_le_right _ _) (by linarith))
  exact abs_sub_le_iff.mpr ⟨he hu (by linarith),he (by linarith) (by linarith)⟩

def width (m : ℕ) := 3 * m^2

def wgt (m n t j : ℕ) : ℝ :=
  hat ((m:ℝ)^2) ((j:ℝ) - t * m) / ((m:ℝ)^2 * n)

variable {m n t j : ℕ}

theorem wgt_nn (m n t j : ℕ) : 0 ≤ wgt m n t j :=
  div_nonneg (le_max_left _ _) (by positivity)

theorem wgt_max (hm : 0 < m) (n t j : ℕ) : wgt m n t j ≤ 1/n := by
  have hh : hat ((m:ℝ)^2) ((j:ℝ)-t*m) ≤ (m:ℝ)^2 :=
    max_le (by positivity) (min_le_left _ _)
  apply (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (m:ℝ)^2*n)).trans
  rw [← div_div,div_self (by positivity : (m:ℝ)^2 ≠ 0)]

theorem wgt_step (hm : 0 < m) (n j : ℕ) {s t : ℕ} (h : s ≤ t) (h' : t ≤ s+1) :
    |wgt m n s j - wgt m n t j| ≤ 1 / ((m:ℝ)*n) := by
  have he : |((j:ℝ)-s*m) - (j-t*m)| ≤ (m:ℝ) := by
    have hh : (s:ℝ) ≤ t := by exact_mod_cast h
    have hh' : (t:ℝ) ≤ s+1 := by exact_mod_cast h'
    have hm' : (0:ℝ) ≤ m := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  unfold wgt
  rw [← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^2*n)]
  apply (div_le_div_of_nonneg_right (hat_move he) (by positivity)).trans
  rw [sq,mul_assoc,← div_div,div_self (by positivity : (m:ℝ) ≠ 0)]

theorem wgt_zero (h : j ≤ t*m ∨ t*m + width m ≤ j) (n : ℕ) : wgt m n t j = 0 := by
  have hh : (j:ℝ) - t*m ≤ 0 ∨ 3*(m:ℝ)^2 ≤ j - t*m := by
    rcases h with h|h
    · left; rw [sub_nonpos]; exact_mod_cast h
    · right; rw [le_sub_iff_add_le', ← Nat.cast_mul]
      unfold width at h
      exact_mod_cast h
  rw [wgt,hat_zero hh,zero_div]

theorem wgt_flat (hm : 0 < m) (n : ℕ) (hj : m^2 ≤ j) (hj' : j ≤ 2*m^2) :
    wgt m n 0 j = 1/n := by
  unfold wgt
  simp only [Nat.cast_zero,zero_mul,sub_zero]
  rw [hat_one (by positivity) (by exact_mod_cast hj) (by exact_mod_cast hj'),
    ← div_div,div_self (by positivity : (m:ℝ)^2 ≠ 0)]

theorem offset_bound (ht : t ≤ 3*m) : t*m ≤ width m := by
  simpa only [width,sq,mul_assoc] using Nat.mul_le_mul_right m ht

theorem shift_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : ℕ → X) (n : ℕ) (ht : t ≤ 3*m) :
    ∑ j ∈ range (width m), wgt m n 0 j • v (t*m+j) =
    ∑ j ∈ range (2*width m), wgt m n t j • v j := by
  have hoff := offset_bound ht
  have he : 2*width m = (t*m + width m) + (width m - t*m) := by omega
  rw [he,sum_range_add,sum_range_add]
  have h₁ : ∑ j ∈ range (t*m), wgt m n t j • v j = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [wgt_zero (Or.inl (mem_range.mp hj).le),zero_smul]
  have h₂ : ∑ j ∈ range (width m - t*m), wgt m n t (t*m+width m+j) •
      v (t*m+width m+j) = 0 := by
    refine sum_eq_zero fun j _ ↦ ?_
    rw [wgt_zero (Or.inr (Nat.le_add_right _ _)),zero_smul]
  rw [h₁,h₂,add_zero,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp [wgt]

theorem near_sq (hm : 0 < m) (hn : 0 < n) {s t : ℕ}
    (h : s ≤ t ∧ t ≤ s+1 ∨ t ≤ s ∧ s ≤ t+1) :
    ∑ j ∈ range (2*width m), (wgt m n s j - wgt m n t j)^2 ≤ (3/(n:ℝ))^2 := by
  have hh (j : ℕ) :
      (wgt m n s j - wgt m n t j)^2 ≤ (1/((m:ℝ)*n))^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rcases h with ⟨hl,hu⟩|⟨hl,hu⟩
    · exact wgt_step hm _ _ hl hu
    · rw [abs_sub_comm]; exact wgt_step hm _ _ hl hu
  apply (sum_le_sum (s := range (2*width m)) fun j _ ↦ hh j).trans
  rw [sum_const,card_range,nsmul_eq_mul,width]
  push_cast
  field_simp
  norm_num

theorem far_sq (hm : 0 < m) {n : ℕ} :
    ((m:ℝ)/n)^2 ≤ ∑ j ∈ range (2*width m), (wgt m n (3*m) j - wgt m n 0 j)^2 := by
  let f := fun j ↦ (wgt m n (3*m) j - wgt m n 0 j)^2
  have he (j : ℕ) (hj : j ∈ Ico (m^2) (2*m^2)) : f j = (1/(n:ℝ))^2 := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    have hh : j ≤ 3*m*m := by nlinarith
    unfold f
    rw [wgt_zero (Or.inl hh),wgt_flat hm n hl hu.le,zero_sub,neg_sq]
  have hh : Ico (m^2) (2*m^2) ⊆ range (2*width m) := by
    intro j hj
    rw [mem_range,width]
    have := (mem_Ico.mp hj).2
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := f) hh (fun _ _ _ ↦ sq_nonneg _))
  rw [sum_congr rfl he,sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*m^2-m^2=m^2 by omega]
  push_cast
  exact le_of_eq (by ring)

end LpO
