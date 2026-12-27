import Perfect.Split

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

/-- Population survival with one common decision before choosing between two children. -/
def surv (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => p * (2*surv p k - (surv p k)^2)

private theorem surv_bound {p : ℝ} (p₀ : 0 ≤ p) (p₁ : p ≤ 1) (k : ℕ) :
    0 ≤ surv p k ∧ surv p k ≤ 1 := by
  induction k with
  | zero => simp [surv]
  | succ k h =>
    rw [surv]
    have h₀ : 0 ≤ 2*surv p k - (surv p k)^2 := by nlinarith [h.1,h.2]
    have h₁ : 2*surv p k - (surv p k)^2 ≤ 1 := by nlinarith [sq_nonneg (surv p k-1)]
    exact ⟨mul_nonneg p₀ h₀, mul_le_one₀ p₁ h₀ h₁⟩

private theorem surv_small {n : ℕ} (hn : 0 < n) :
    ∃ k, surv ((1+1/(n:ℝ))/2) k ≤ 3/n := by
  let r := 1/(n:ℝ)
  let p := (1+r)/2
  have hr : 0 < r := by unfold r; positivity
  by_contra! h
  have hs : ∀ k, surv p k ≤ 1 - k*r^2 := by
    intro k
    induction k with
    | zero => simp [surv]
    | succ k ih =>
      have hq : 3*r < surv p k := by
        simpa only [r, p, div_eq_mul_inv, one_mul] using h k
      have hq' := mul_pos (sub_pos.mpr hq) (show 0 < surv p k by linarith)
      have hd : r^2 ≤ surv p k - p * (2*surv p k - (surv p k)^2) := by
        unfold p
        nlinarith [mul_nonneg hr.le (sq_nonneg (surv p k)), mul_lt_mul_of_pos_left hq hr]
      rw [surv]
      push_cast
      linarith
  have hu := hs (n^2)
  have he : ((n^2:ℕ):ℝ)*r^2 = 1 := by
    unfold r
    push_cast
    field_simp
  have hl : 3/(n:ℝ) < surv p (n^2) := h _
  linarith [show 0 < 3/(n:ℝ) by positivity]

private theorem branch_cost (μ : Measure ℝ) [IsFiniteMeasure μ]
    {M H G : Set ℝ} (hH : IsOpen H) (hG : IsOpen G)
    {p q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hM : μ.real M ≤ p * μ.real univ)
    (hu : (μ.restrict M).real H ≤ q * (μ.restrict M).real univ)
    (hv : (μ.restrict (M \ H)).real G ≤ q * (μ.restrict (M \ H)).real univ) :
    μ.real (M ∩ (H ∪ G)) ≤ p*(2*q-q^2) * μ.real univ := by
  rw [measureReal_restrict_apply hH.measurableSet, measureReal_restrict_apply_univ, inter_comm] at hu
  rw [measureReal_restrict_apply hG.measurableSet, measureReal_restrict_apply_univ] at hv
  have he := measureReal_inter_add_diff (μ := μ) (s := M) hH.measurableSet
  have huv := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hq')
  have hm := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*q-q^2 by nlinarith)
  have he' : M ∩ (H ∪ G) = (M ∩ H) ∪ (G ∩ (M \ H)) := by ext; simp; tauto
  rw [he']
  refine (measureReal_union_le _ _).trans ?_
  linarith only [hm,huv,hv,congrArg (fun z : ℝ => q*z) he]

private theorem iter_short {n : ℕ} (hn : 0 < n) {s d : ℝ} (hs : 1 ≤ s)
    (hs' : s ≤ 2) (hd : 0 ≤ d) (hd' : d ≤ 1/(10*n))
    (k : ℕ) {P : Set ℝ} (hP : Preperfect P) (hp : P.Nonempty)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ H : Set ℝ, IsOpen H ∧ covers P H s d ∧
       μ.real H ≤ surv ((1+1/(n:ℝ))/2) k * μ.real univ := by
  induction k generalizing P μ with
  | zero =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨univ, isOpen_univ, fun _ _ _ ↦ ⟨a,ha,mem_univ _⟩, by simp [surv]⟩
  | succ k ih =>
    obtain ⟨A,B,M,hA,hB,ho,hM,ht⟩ := split μ hP hp hn hs hs' hd hd'
    obtain ⟨H,hH,hC,hu⟩ := ih hA.1 hA.2 (μ.restrict M)
    obtain ⟨G,hG,hD,hv⟩ := ih hB.1 hB.2 (μ.restrict (M \ H))
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hs₁ : (1+1/(n:ℝ))/2 ≤ 1 := by
      linarith [one_div_le_one_div_of_le zero_lt_one hn']
    have hq := surv_bound (by positivity) hs₁ k
    exact ⟨_,ho.inter (hH.union hG), ht H G hC hD,
      branch_cost μ hH hG hq.1 hq.2 hM hu hv⟩

theorem short {n : ℕ} (hn : 0 < n) {s d : ℝ} (hs : 1 ≤ s)
    (hs' : s ≤ 2) (hd : 0 ≤ d) (hd' : d ≤ 1/(10*n))
    {P : Set ℝ} (hP : Preperfect P) (hp : P.Nonempty)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ H : Set ℝ, IsOpen H ∧ covers P H s d ∧ μ.real H ≤ 3/n * μ.real univ := by
  obtain ⟨k,hk⟩ := surv_small hn
  obtain ⟨H,ho,hc,h⟩ := iter_short hn hs hs' hd hd' k hP hp μ
  exact ⟨_,ho,hc,h.trans (mul_le_mul_of_nonneg_right hk measureReal_nonneg)⟩

end PerfectCopies
