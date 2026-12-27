import Bidual.Space

/-!
# An upper quadratic estimate for disjoint blocks

In a sum of disjoint blocks each increment sees at most two nonzero
summands. This forces every functional to be small on sufficiently late
blocks, without any compactness hypothesis on the dual.
-/
noncomputable section
open Finset
namespace Bidual

variable {ι : Type*} [DecidableEq ι]

def Separate (z : ι → H) (S : Finset ι) : Prop :=
  ∀ p : Site, ∀ i ∈ S, ∀ j ∈ S, vals (z i) p ≠ 0 → vals (z j) p ≠ 0 → i = j

lemma Separate.count {z : ι → H} {S : Finset ι} (h : Separate z S) (e : Jump) :
    #(S.filter fun i => e.diff (vals (z i)) ≠ 0) ≤ 2 := by
  let T (p : Site) := S.filter fun i => vals (z i) p ≠ 0
  have ht (p : Site) : #(T p) ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact h p i hi j hj hi' hj'
  apply (card_le_card (t := T (e.p,e.a) ∪ T (e.p,e.b)) _).trans
  · exact (card_union_le _ _).trans (Nat.add_le_add (ht _) (ht _))
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    simp only [mem_union, T, mem_filter,hi,true_and]
    by_contra! h0
    simp [Jump.diff,h0.1,h0.2] at he

omit [DecidableEq ι] in
lemma at_most_two (f : ι → ℝ) (S : Finset ι) (h : #(S.filter fun i => f i ≠ 0) ≤ 2) :
    (∑ i ∈ S, f i)^2 ≤ 2 * ∑ i ∈ S, (f i)^2 := by
  let T := S.filter fun i => f i ≠ 0
  have he : ∑ i ∈ T, f i = ∑ i ∈ S, f i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    by_contra hh
    exact hn (mem_filter.mpr ⟨hi,hh⟩)
  have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  rw [← he]
  exact hc.trans (mul_le_mul (by exact_mod_cast h)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

omit [DecidableEq ι] in
lemma vals_sum (z : ι → H) (S : Finset ι) (p : Site) :
    vals (∑ i ∈ S, z i) p = ∑ i ∈ S, vals (z i) p := by
  simp [vals,map_sum]

omit [DecidableEq ι] in
lemma diff_sum (z : ι → H) (S : Finset ι) (e : Jump) :
    e.diff (vals (∑ i ∈ S, z i)) = ∑ i ∈ S, e.diff (vals (z i)) := by
  simp only [Jump.diff,vals_sum,← sum_sub_distrib,← mul_sum]

lemma Separate.upper {z : ι → H} {T : Finset ι} (h : Separate z T)
    (hn : ∀ i ∈ T, ‖z i‖ ≤ 1) :
    ‖∑ i ∈ T, z i‖ ^ 2 ≤ 32768 * (T.card : ℝ) := by
  have hu : Bound (vals (∑ i ∈ T, z i)) (2 * ∑ _i ∈ T, (64:ℝ)^2) := by
    intro S hs
    calc
      energy (vals (∑ i ∈ T, z i)) S
          ≤ ∑ e ∈ S, (2 * ∑ i ∈ T, e.diff (vals (z i))^2) := by
            apply sum_le_sum
            intro e _
            rw [diff_sum]
            exact at_most_two _ _ (h.count e)
      _ = 2 * ∑ i ∈ T, energy (vals (z i)) S := by
            rw [← mul_sum,sum_comm]
            rfl
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro i hi
        apply (vals_bound (z i) S hs).trans
        exact pow_le_pow_left₀ (by positivity) (by linarith [hn i hi]) _
  apply (norm_bound_sq hu).trans
  simp only [sum_const,nsmul_eq_mul]
  linarith

lemma late_blocks (f : Dual) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ z : H, (∃ m, Ends (vals z) m) → Starts (vals z) n →
                           |f z| ≤ ε * ‖z‖ := by
  by_contra! hb
  have one (n : ℕ) : ∃ (z : H) (m : ℕ), n < m ∧ Ends (vals z) m ∧
                        Starts (vals z) n ∧ ‖z‖ ≤ 1 ∧ ε < f z := by
    obtain ⟨w,⟨m,hm⟩,hn,hw⟩ := hb n
    have hw0 : 0 < ‖w‖ := by
      by_contra! h0
      have hh := norm_le_zero_iff.mp h0
      rw [hh,map_zero,norm_zero,abs_zero,mul_zero] at hw
      exact lt_irrefl _ hw
    let r : ℝ := if 0 ≤ f w then 1 / ‖w‖ else -(1 / ‖w‖)
    refine ⟨r • w,max m (n+1),by omega,?_,?_,?_,?_⟩
    · intro p hp
      simp [hm p ((le_max_left _ _).trans_lt hp)]
    · intro p hp
      simp [hn p hp]
    · rw [norm_smul,Real.norm_eq_abs]
      unfold r
      split <;> simp only [abs_neg,abs_of_pos (inv_pos.mpr hw0),one_div, inv_mul_cancel₀ hw0.ne',le_refl]
    · rw [map_smul,smul_eq_mul]
      unfold r
      split
      · next h => rw [abs_of_nonneg h] at hw; field_simp; linarith
      · next h => rw [abs_of_neg (not_le.mp h)] at hw; field_simp; linarith
  choose v u hv using one
  let q : ℕ → ℕ := Nat.rec 0 (fun _ a => u a)
  have hq (i : ℕ) : q (i+1) = u (q i) := rfl
  have hmono : StrictMono q := strictMono_nat_of_lt_succ fun i => (hv (q i)).1
  let z (i : ℕ) := v (q i)
  have hs (N : ℕ) : Separate z (range N) := by
    intro p i _ j _ hi hj
    rcases lt_trichotomy i j with h|h|h
    · have hp : p.2 ≤ u (q i) :=
        le_of_not_gt fun hh => hi ((hv (q i)).2.1 p hh)
      exact (hj ((hv (q j)).2.2.1 p (hp.trans (hmono.monotone h)))).elim
    · exact h
    · have hp : p.2 ≤ u (q j) :=
        le_of_not_gt fun hh => hj ((hv (q j)).2.1 p hh)
      exact (hi ((hv (q i)).2.2.1 p (hp.trans (hmono.monotone h)))).elim
  obtain ⟨N,hN⟩ := exists_nat_gt (‖f‖^2 * 32768 / ε^2)
  have hlarge := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hN
  have hpos : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  let w := ∑ i ∈ range N, z i
  have hb' : ‖w‖ ^ 2 ≤ 32768 * (N:ℝ) := by
    simpa [w] using (hs N).upper (fun i _ => (hv (q i)).2.2.2.1)
  have hlo : (N:ℝ) * ε ≤ ‖f‖ * ‖w‖ := by
    have hl : (N:ℝ) * ε ≤ f w := by
      unfold w
      rw [map_sum]
      simpa using sum_le_sum (s := range N) (f := fun _ => ε) (g := fun i => f (z i))
        fun i _ => (hv (q i)).2.2.2.2.le
    exact hl.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using f.le_opNorm w))
  have hs1 := pow_le_pow_left₀ (show 0 ≤ (N:ℝ) * ε by positivity) hlo 2
  rw [mul_pow,mul_pow] at hs1
  nlinarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg ‖f‖),mul_lt_mul_of_pos_right hlarge hpos]

end Bidual

