import Cube.HighRank
import Cube.Interpolation
import Cube.SparseBound

/-! Conditional estimate for the exceptional incidences. -/

namespace Cube

open Finset Module Filter Table
open scoped Classical Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {o : ι}
  {η s b : ℝ} {k m t : ℕ}

theorem threshold_pos (m t : ℕ) : 0 < threshold m t := by unfold threshold; positivity

theorem SignEstimates.envelope_bound (hx : SignEstimates (normals o) (Fintype.card ι) η)
    (hη : 0 < η) (hs : 0 < s) (hb : 0 < b) (hb' : b < 1)
    (hm : SmallChance (b^(k+1)) m) (hp : (3/4 : ℝ)^t ≤ b^(k+1))
    (ha : (16 * η^k)^(Fintype.card ι) * (2*Fintype.card ι : ℝ)^(2*m*t) ≤
      (s^(k+1))^(Fintype.card ι)) {j : ℕ} (hj : j ≤ Fintype.card ι - 1) :
    ((Family o (threshold m t) j).card : ℝ) ≤
      envelope s b (Fintype.card ι) j * ((normals o).card.choose j : ℝ) := by
  let n := Fintype.card ι
  let V := normals o
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨o⟩
  have ht : j ≤ n * threshold m t :=
    hj.trans ((Nat.sub_le n _).trans (Nat.le_mul_of_pos_right _ (threshold_pos m t)))
  by_cases he : j = n-1
  · subst j
    have hu := (Nat.mul_le_mul_left 16 (card_le_card
      (denseAt_extra (V := V) ht))).trans hx.top
    have hu' : 16 * ((Family o (threshold m t) (n-1)).card : ℝ) ≤
        (V.card.choose (n-1) : ℝ) := by exact_mod_cast hu
    have hv : 0 ≤ s^n * (V.card.choose (n-1) : ℝ) := by positivity
    change _ ≤ envelope s b n (n-1) * (V.card.choose (n-1) : ℝ)
    simp only [envelope, Nat.sub_self, pow_zero, mul_one, if_true]
    linarith
  · have hj' : j < n-1 := lt_of_le_of_ne hj he
    have hv : 0 < (normals o).card := by rw [card_normals]; positivity
    have h₁ := hx.low hη hv hj' ht
    have h₂ := sparse_bound o (by positivity) hm hp (hj'.trans_le (Nat.sub_le _ _))
    refine (blend hs hb hη (by positivity) (by positivity) ha h₁ h₂).trans ?_
    change s^n * b^(n-j) * (V.card.choose j : ℝ) ≤
      envelope s b n j * (V.card.choose j : ℝ)
    rw [envelope, if_neg he, add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hb.le hb'.le (Nat.sub_le_sub_right (Nat.sub_le _ _) _))
      (by positivity)) (by positivity)

theorem SignEstimates.eighth (hx : SignEstimates (normals o) (Fintype.card ι) η)
    (hη : 0 < η) (hs : 0 < s) (hb : 0 < b) (hb' : b < 1)
    (hm : SmallChance (b^(k+1)) m) (hp : (3/4 : ℝ)^t ≤ b^(k+1))
    (ha : (16 * η^k)^(Fintype.card ι) * (2*Fintype.card ι : ℝ)^(2*m*t) ≤
      (s^(k+1))^(Fintype.card ι))
    (he : (s*(1+b))^(Fintype.card ι) ≤ 1/16) :
    8 * densePairs (normals o) (Fintype.card ι * threshold m t) ≤
      (normals o).card.choose (Fintype.card ι - 1) := by
  have hu := dense_sum (V := normals o) (t := Fintype.card ι * threshold m t)
    (envelope s b (Fintype.card ι)) (by
      rw [finrank_pi]
      exact fun _ hj => hx.envelope_bound hη hs hb hb' hm hp ha hj)
  rw [finrank_pi] at hu
  have hh := hu.trans (mul_le_mul_of_nonneg_left (envelope_sum hs hb he) (by positivity))
  have hl : 8 * (densePairs (normals o) (Fintype.card ι * threshold m t) : ℝ) ≤
      ((normals o).card.choose (Fintype.card ι - 1) : ℝ) := by linarith
  exact_mod_cast hl

/-- For each exponential error rate supplied by the sign-matrix result,
there is one dimension-independent density threshold. -/
theorem eventual_eighth (hη : 0 < η) (hη' : η < 1) :
    ∃ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I),
      Fintype.card I = n → SignEstimates (normals x) n η →
      8 * densePairs (normals x) (n*L) ≤ (normals x).card.choose (n-1) := by
  obtain ⟨s, b, k, hs, hb, hb', hu, hk⟩ := choose_parameters hη hη'
  obtain ⟨m, _, hm⟩ := choose_m (by positivity : 0 < b^(k+1))
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨t, ht⟩ := (hp.eventually_lt_const (by positivity : 0 < b^(k+1))).exists
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hu
  refine ⟨threshold m t, ?_⟩
  filter_upwards [absorb_polynomial hs hη hk (2*m*t),
    hv.eventually_lt_const (by norm_num : (0 : ℝ) < 1/16)] with n ha he
  intro I f d x hcard hx
  subst n
  exact hx.eighth hη hs hb hb' hm ht.le ha he.le

end
end Cube
