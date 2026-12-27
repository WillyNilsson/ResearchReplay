import Oscillation.Phases

/-!
Amplify arbitrarily small nonzero Fourier gains. One moment calculation controls every
choice of input angle, and hence needs no regularity or equidistribution assumption.
-/
namespace Oscillation
noncomputable section

def cost (L : ℝ) : ℝ := (8 * L)^8

lemma one_lt_cost {L : ℝ} (hL : 1 < L) : 1 < cost L :=
  one_lt_pow₀ (by linarith : 1 < 8 * L) (by decide : (8 : ℕ) ≠ 0)

lemma choose_times {L : ℝ} (hL : 1 < L) :
    ∃ m : ℕ, 0 < m ∧ (1 - 1 / cost L) ^ m < 1 / 2 := by
  have hc : 0 < cost L := by linarith [one_lt_cost hL]
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/2 by norm_num)
    (show 1 - 1 / cost L < 1 from sub_lt_self _ (by positivity))
  refine ⟨m, ?_, hm⟩
  by_contra! h
  have : m = 0 := by omega
  rw [this, pow_zero] at hm
  norm_num at hm

lemma choose_repeats {L a : ℝ} (hL : 1 < L) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ 4 * L ≤ (1 + a ^ 2 / 2) ^ k ∧
        (1 + a ^ 2 / 2) ^ k ≤ 8 * L := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (show 1 ≤ 4 * L by linarith)
    (show 1 < 1 + a ^ 2 / 2 by simp; positivity)
  refine ⟨k+1, Nat.succ_pos _, hk'.le, ?_⟩
  rw [pow_succ]
  calc
    _ ≤ 4 * L * 2 := mul_le_mul hk (by nlinarith) (by positivity) (by linarith)
    _ = _ := by ring

def fail (L z : ℝ) : ℝ := if z ≤ 2 * L then 1 else 0

lemma fail_bound {L z : ℝ} (hL : 1 < L) (hz : 0 ≤ z) :
    z ^ 2 ≤ 2 * L * z + (1 / cost L) * z ^ 4 + cost L * (1 - fail L z) := by
  have hc : 0 < cost L := by linarith [one_lt_cost hL]
  unfold fail
  split_ifs with h
  · have := mul_le_mul_of_nonneg_right h hz
    nlinarith [show 0 ≤ 1 / cost L * z ^ 4 by positivity]
  · have ht : z^2 ≤ (1 / cost L) * z ^ 4 + cost L := by
      field_simp
      nlinarith [sq_nonneg (z^2 - cost L)]
    nlinarith

lemma fail_mean {k : ℕ} {a L : ℝ} (hL : 1 < L) (ha : |a| ≤ 1)
    (hk : 4 * L ≤ (1 + a ^ 2 / 2) ^ k) (hk' : (1 + a ^ 2 / 2) ^ k ≤ 8 * L)
    (v : Fin k → ℝ) : mean (fun w ↦ fail L (score a v w)) ≤ 1 - 1 / cost L := by
  have hc : 0 < cost L := by linarith [one_lt_cost hL]
  have h4 : 1 / cost L * mean (fun w ↦ score a v w ^ 4) ≤ 1 := by
    have hu := (score_four ha v).trans (pow_le_pow_left₀ (by positivity) hk' 8)
    rw [one_div, inv_mul_le_iff₀ hc, mul_one]
    exact hu
  have h := mean_mono fun w ↦ fail_bound hL (score_nonneg ha v w)
  rw [score_two, mean_add, mean_add, mean_const_mul, mean_const_mul, mean_const_mul,
    mean_sub, mean_const, score_mean] at h
  have hu : 1 / cost L ≤ 1 - mean (fun w ↦ fail L (score a v w)) := by
    rw [div_le_iff₀ hc]
    nlinarith
  linarith


def hit {m k : ℕ} (a L : ℝ) (v : Fin m → Fin k → ℝ)
    (w : Fin m → Fin k → Fin 4) : ℝ :=
  1 - ∏ i, fail L (score a (v i) (w i))

lemma hit_eq {m k : ℕ} (a L : ℝ) (v : Fin m → Fin k → ℝ)
    (w : Fin m → Fin k → Fin 4) :
    hit a L v w = if (∃ i, 2 * L < score a (v i) (w i)) then 1 else 0 := by
  unfold hit
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (show fail L (score a (v i) (w i)) = 0 by simp [fail, not_le.mpr hi]), sub_zero]
  · push Not at h
    simp [fail, h]

lemma hit_mean {m k : ℕ} {a L : ℝ}
    (hL : 1 < L) (ha : |a| ≤ 1)
    (hm : (1 - 1 / cost L)^m < 1 / 2)
    (hk : 4 * L ≤ (1 + a ^ 2 / 2) ^ k) (hk' : (1 + a ^ 2 / 2) ^ k ≤ 8 * L)
    (v : Fin m → Fin k → ℝ) : 1 / 2 ≤ mean (hit a L v) := by
  unfold hit
  rw [mean_sub, mean_const, mean_prod (fun i w ↦ fail L (score a (v i) w))]
  have hh : (∏ i, mean (fun w ↦ fail L (score a (v i) w))) ≤ (1 - 1 / cost L)^m := by
    calc
      _ ≤ ∏ _i : Fin m, (1 - 1 / cost L) := by
        apply Finset.prod_le_prod
        · intro i _
          apply mean_nonneg
          intro w
          unfold fail
          split <;> norm_num
        · exact fun i _ ↦ fail_mean hL ha hk hk' (v i)
      _ = _ := by simp
  linarith

end
end Oscillation

