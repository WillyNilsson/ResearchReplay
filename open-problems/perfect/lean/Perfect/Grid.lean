import Perfect.Bins

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

theorem inner_mesh {K n : ℕ} (hK : 0 < K) {a : Fin n → ℝ} (ha : Function.Injective a) :
    ∃ h : ℝ, 0 < h ∧ ∀ i j, i ≠ j → K*h ≤ |a i-a j| := by
  obtain ⟨B,hB⟩ :=
    (Set.finite_range (fun b : Fin n × Fin n ↦ 1/|a b.1-a b.2|)).bddAbove
  refine ⟨(1/(|B|+1))/K,by positivity,?_⟩
  intro i j h
  have hc : 1/|a i-a j| ≤ B := hB ⟨(i,j),rfl⟩
  have hpos : 0 < |a i-a j| := abs_pos.mpr (sub_ne_zero.mpr (ha.ne h))
  rw [mul_div_cancel₀ _ (by positivity : (K:ℝ) ≠ 0)]
  have hu := one_div_le_one_div_of_le (by positivity : 0 < 1/|a i-a j|)
    (by linarith [le_abs_self B] : 1/|a i-a j| ≤ |B|+1)
  simpa using hu

theorem outer_mesh {n : ℕ} {h : ℝ} (hh : 0 < h) (a : Fin n → ℝ) :
    ∃ m : ℕ, 0 < m ∧ (∀ i, |a i|/((10*m:ℕ):ℝ) ≤ h) ∧
        ∀ i j, |a i-a j|/((10*m:ℕ):ℝ) ≤ h := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i ↦ |a i|)).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_gt ((|C|+1)/h)
  have hc : ∀ i, |a i| ≤ |C| := fun i ↦ le_trans (hC ⟨i,rfl⟩) (le_abs_self _)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hm'' := (div_lt_iff₀ hh).mp hm
  have hmp : 0 < m := by exact_mod_cast hm'
  refine ⟨m,hmp, ?_, ?_⟩
  · intro i
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [hc i, abs_nonneg C]
  · intro i j
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [abs_sub (a i) (a j), hc i, hc j, abs_nonneg C]

theorem scale_bounds {M : ℕ} (j : Fin M) : 1 ≤ scale j ∧ scale j ≤ 2 := by
  have hm := Nat.zero_lt_of_lt j.isLt
  have hj : (j.val:ℝ) / M ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast j.isLt.le)
  unfold scale
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith

theorem scale_cover {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) :
    ∃ j : Fin M, t ∈ Icc (scale j) (scale j+1/M) := by
  let z := (t-1)*M
  have hh : 0 ≤ z := mul_nonneg (sub_nonneg.mpr ht.1) (Nat.cast_nonneg _)
  have he : z ≤ M := by
    unfold z
    nlinarith [mul_le_mul_of_nonneg_right ht.2 (Nat.cast_nonneg (α := ℝ) M)]
  let j : Fin M := ⟨min ⌊z⌋₊ (M-1),by omega⟩
  have hj : (j.val:ℝ) ≤ z := le_trans
    (by exact_mod_cast (show j.val ≤ ⌊z⌋₊ from min_le_left _ _)) (Nat.floor_le hh)
  have hj' : z ≤ (j.val:ℝ)+1 := by
    by_cases h : ⌊z⌋₊ ≤ M-1
    · have h' : j.val = ⌊z⌋₊ := min_eq_left h
      rw [h']
      exact (Nat.lt_floor_add_one _).le
    · have h' : j.val+1 = M := by change min ⌊z⌋₊ (M-1)+1 = M; omega
      exact he.trans_eq (by exact_mod_cast h'.symm)
  unfold z at hj hj'
  use j
  unfold scale
  rw [mem_Icc]
  constructor
  · linarith [(div_le_iff₀ (by positivity : 0 < (M:ℝ))).mpr hj]
  · have h := (le_div_iff₀ (by positivity : 0 < (M:ℝ))).mpr hj'
    rw [add_div] at h
    linarith

end PerfectCopies
