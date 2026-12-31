/-
MQPair: the quantitative cross-pairing estimate (Lemma arc:pair), finite-factor part.

Manuscript statement (Lemma arc:pair). Given η, δ > 0 there is a bounded operator
M on the Hilbert space H, independent of all list choices, with this property.
For each first list S there is a continuous seminorm D_S with
(E D_S(v)^2)^{1/2} ≤ η. For every pair of outcomes with D_S(v), D_{S'}(v') ≤ 1,
  | Q̃_v(P'_{v'}) − conj ⟨F_v, M F'_{v'}⟩ | ≤ δ.

Proof structure in the manuscript. Fix dyadic t. The test seminorm is
  W_t = ‖P‖+‖Q‖+‖F‖ + t^{-ν}(‖P−P^t‖+‖Q−Q^t‖) + t^{-r}‖F−F^t‖ + t^2(‖p^t‖_∂+‖q^t‖_∂),
with RMS bound K independent of t, and D = W_t / C. The expansion (arc:mean)
gives Q^t(P'^t) = conj⟨F^t, M_t F'^t⟩ + (error ≤ t^b ‖q^t‖_∂ ‖p'^t‖_∂), with
‖M_t‖ ≤ t^{-a}. Passing tests gives the total error
  C² t^{b−4} + 3C² t^ν + 3C² t^{r−a},
and t is chosen small.

Formalized here.
* `rms_rescale`: if Σ w W² ≤ K² then D = W/(K/η) has Σ w D² ≤ η² (the choice
  of the normalizing constant, for any finite weighted law).
* `Outcome`, `W`: the data of one outcome at level t (center sums P, P^t in a
  complex normed space X, dual sums Q, Q^t as complex functionals, Hilbert
  features F, F^t, boundary norms p, q) and the concrete test functional W_t.
* `test_bounds`: W_t ≤ C yields each individual bound used in the proof.
* `center_comparison`: ‖Q(P') − Q^t(P'^t)‖ ≤ 3C² ε.
* `hilbert_comparison`: ‖⟨F,MF'⟩ − ⟨F^t,MF'^t⟩‖ ≤ 3C² ε L for ‖M‖ ≤ L.
* `boundary_remainder`: t^b q p' ≤ C² t^{b−4} from t² q ≤ C, t² p' ≤ C.
* `pair_estimate` (new main step): the full error bound
  C² t^{b−4} + 3C² t^ν + 3C² t^{r−a} for every pair passing the tests.
* `exists_small_t`: a t ∈ (0,1] making that sum at most δ.
* `cross_pairing_estimate` (main): given the family M_t with ‖M_t‖ ≤ t^{-a}, there is
  t (hence M = M_t) such that every pair of outcomes passing the tests at level t
  and satisfying the expansion bound has pairing error ≤ δ. Interchanging the
  outcomes is covered since the statement quantifies over all ordered pairs.

Remaining (not formalized, taken as hypotheses or omitted):
* the expansion identity (arc:mean) with remainder t^b‖q‖‖p'‖ and the bound
  ‖M_{βh_t}‖ ≤ t^{-a} (hypotheses `hexp`, `hM`);
* the RMS bound for W_t uniform in t (Gaussian/Rademacher moment estimates
  arc:gauss, arc:error, arc:herror); only the rescaling step is proved;
* that W_t is a seminorm in the coefficients, dyadic restriction on t (we
  allow any t ∈ (0,1]), real parts, and the ultraproduct passage.
-/
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MQPair

open scoped InnerProductSpace ComplexConjugate

/-! ### Rescaling the test functional -/

theorem rms_rescale {ι : Type*} (s : Finset ι) (w Wv : ι → ℝ) {K η : ℝ}
    (hK : 0 < K) (_hη : 0 < η) (h : ∑ i ∈ s, w i * Wv i ^ 2 ≤ K ^ 2) :
    ∑ i ∈ s, w i * (Wv i / (K / η)) ^ 2 ≤ η ^ 2 := by
  have e : ∀ i ∈ s, w i * (Wv i / (K / η)) ^ 2 = (η / K) ^ 2 * (w i * Wv i ^ 2) := by
    intro i _
    rw [div_div_eq_mul_div, mul_comm (Wv i) η, mul_div_right_comm]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  have hq : (η / K) ^ 2 * K ^ 2 = η ^ 2 := by
    rw [← mul_pow, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hK.ne', mul_one]
  calc (η / K) ^ 2 * ∑ i ∈ s, w i * Wv i ^ 2 ≤ (η / K) ^ 2 * K ^ 2 :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = η ^ 2 := hq

/-! ### Real power helpers -/

theorem rpow_exp_antitone {t ν γ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (h : ν ≤ γ) :
    t ^ γ ≤ t ^ ν := by
  have e : γ = ν + (γ - ν) := by ring
  rw [e, Real.rpow_add ht0]
  have h1 : t ^ (ν + (γ - ν) - ν) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
  have e2 : ν + (γ - ν) - ν = γ - ν := by ring
  rw [e2] at h1
  have h2 : 0 ≤ t ^ ν := Real.rpow_nonneg ht0.le _
  calc t ^ ν * t ^ (γ - ν) ≤ t ^ ν * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = t ^ ν := mul_one _

theorem scale_bound {t e x C : ℝ} (ht : 0 < t) (hx : t ^ (-e) * x ≤ C) :
    x ≤ C * t ^ e := by
  have h1 : t ^ e * t ^ (-e) = 1 := by
    rw [← Real.rpow_add ht]; simp
  calc x = t ^ e * (t ^ (-e) * x) := by rw [← mul_assoc, h1, one_mul]
    _ ≤ t ^ e * C := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg ht.le _)
    _ = C * t ^ e := mul_comm _ _

theorem norm_add3_le' {V : Type*} [SeminormedAddCommGroup V] (x y z : V) :
    ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  have h1 := norm_add_le (x + y) z
  have h2 := norm_add_le x y
  linarith

/-! ### Outcome data and the test functional -/

/-- The data of one selected outcome at a fixed level `t`. -/
structure Outcome (X H : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  P : X
  Pt : X
  Q : X →L[ℂ] ℂ
  Qt : X →L[ℂ] ℂ
  F : H
  Ft : H
  p : ℝ
  q : ℝ
  p_nonneg : 0 ≤ p
  q_nonneg : 0 ≤ q

section Main

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The test functional `W_{t,S}` of the manuscript evaluated at an outcome. -/
noncomputable def W (t ν r : ℝ) (o : Outcome X H) : ℝ :=
  ‖o.P‖ + ‖o.Q‖ + ‖o.F‖ + t ^ (-ν) * (‖o.P - o.Pt‖ + ‖o.Q - o.Qt‖)
    + t ^ (-r) * ‖o.F - o.Ft‖ + t ^ 2 * (o.p + o.q)

theorem test_bounds {t ν r C : ℝ} (ht : 0 < t) (o : Outcome X H) (h : W t ν r o ≤ C) :
    ‖o.P‖ ≤ C ∧ ‖o.Q‖ ≤ C ∧ ‖o.F‖ ≤ C ∧ ‖o.P - o.Pt‖ ≤ C * t ^ ν ∧
    ‖o.Q - o.Qt‖ ≤ C * t ^ ν ∧ ‖o.F - o.Ft‖ ≤ C * t ^ r ∧
    t ^ 2 * o.p ≤ C ∧ t ^ 2 * o.q ≤ C := by
  unfold W at h
  have a1 := norm_nonneg o.P
  have a2 := norm_nonneg o.Q
  have a3 := norm_nonneg o.F
  have a4 := norm_nonneg (o.P - o.Pt)
  have a5 := norm_nonneg (o.Q - o.Qt)
  have a6 := norm_nonneg (o.F - o.Ft)
  have tν : 0 ≤ t ^ (-ν) := Real.rpow_nonneg ht.le _
  have tr : 0 ≤ t ^ (-r) := Real.rpow_nonneg ht.le _
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have b1 : 0 ≤ t ^ (-ν) * ‖o.P - o.Pt‖ := mul_nonneg tν a4
  have b2 : 0 ≤ t ^ (-ν) * ‖o.Q - o.Qt‖ := mul_nonneg tν a5
  have b3 : 0 ≤ t ^ (-r) * ‖o.F - o.Ft‖ := mul_nonneg tr a6
  have b4 : 0 ≤ t ^ 2 * o.p := mul_nonneg t2 o.p_nonneg
  have b5 : 0 ≤ t ^ 2 * o.q := mul_nonneg t2 o.q_nonneg
  rw [mul_add, mul_add] at h
  exact ⟨by linarith, by linarith, by linarith, scale_bound ht (by linarith),
    scale_bound ht (by linarith), scale_bound ht (by linarith), by linarith, by linarith⟩

theorem center_comparison (Q Qt : X →L[ℂ] ℂ) (P Pt : X) {C ε : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hQ : ‖Q‖ ≤ C) (hP : ‖P‖ ≤ C) (hdQ : ‖Q - Qt‖ ≤ C * ε) (hdP : ‖P - Pt‖ ≤ C * ε) :
    ‖Q P - Qt Pt‖ ≤ 3 * C ^ 2 * ε := by
  have e : Q P - Qt Pt = Q (P - Pt) + (Q - Qt) Pt := by
    rw [map_sub, ContinuousLinearMap.sub_apply]; ring
  have hPt : ‖Pt‖ ≤ C + C * ε := by
    have h := norm_sub_le P (P - Pt)
    rw [sub_sub_cancel] at h
    linarith
  have h1 : ‖Q (P - Pt)‖ ≤ C * (C * ε) :=
    (Q.le_opNorm _).trans (mul_le_mul hQ hdP (norm_nonneg _) hC)
  have h2 : ‖(Q - Qt) Pt‖ ≤ C * ε * (C + C * ε) :=
    ((Q - Qt).le_opNorm _).trans
      (mul_le_mul hdQ hPt (norm_nonneg _) (mul_nonneg hC hε0))
  have hεε : ε * ε ≤ ε := by
    have := mul_le_mul_of_nonneg_right hε1 hε0
    linarith
  have h3 : C ^ 2 * (ε * ε) ≤ C ^ 2 * ε := mul_le_mul_of_nonneg_left hεε (sq_nonneg C)
  rw [e]
  calc ‖Q (P - Pt) + (Q - Qt) Pt‖ ≤ ‖Q (P - Pt)‖ + ‖(Q - Qt) Pt‖ := norm_add_le _ _
    _ ≤ C * (C * ε) + C * ε * (C + C * ε) := add_le_add h1 h2
    _ ≤ 3 * C ^ 2 * ε := by nlinarith [h3]

theorem hilbert_comparison (M : H →L[ℂ] H) (F Ft F' Ft' : H) {C ε L : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hM : ‖M‖ ≤ L)
    (hF : ‖F‖ ≤ C) (hF' : ‖F'‖ ≤ C) (hdF : ‖F - Ft‖ ≤ C * ε)
    (hdF' : ‖F' - Ft'‖ ≤ C * ε) :
    ‖⟪F, M F'⟫_ℂ - ⟪Ft, M Ft'⟫_ℂ‖ ≤ 3 * C ^ 2 * ε * L := by
  have hL : 0 ≤ L := (norm_nonneg M).trans hM
  have e : ⟪F, M F'⟫_ℂ - ⟪Ft, M Ft'⟫_ℂ
      = ⟪F - Ft, M F'⟫_ℂ + ⟪Ft, M (F' - Ft')⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  have hFt : ‖Ft‖ ≤ C + C * ε := by
    have h := norm_sub_le F (F - Ft)
    rw [sub_sub_cancel] at h
    linarith
  have hMF' : ‖M F'‖ ≤ L * C :=
    (M.le_opNorm _).trans (mul_le_mul hM hF' (norm_nonneg _) hL)
  have hMd : ‖M (F' - Ft')‖ ≤ L * (C * ε) :=
    (M.le_opNorm _).trans (mul_le_mul hM hdF' (norm_nonneg _) hL)
  have i1 := norm_inner_le_norm (𝕜 := ℂ) (F - Ft) (M F')
  have i2 := norm_inner_le_norm (𝕜 := ℂ) Ft (M (F' - Ft'))
  have h1 : ‖⟪F - Ft, M F'⟫_ℂ‖ ≤ C * ε * (L * C) :=
    i1.trans (mul_le_mul hdF hMF' (norm_nonneg _) (mul_nonneg hC hε0))
  have h2 : ‖⟪Ft, M (F' - Ft')⟫_ℂ‖ ≤ (C + C * ε) * (L * (C * ε)) :=
    i2.trans (mul_le_mul hFt hMd (norm_nonneg _) (add_nonneg hC (mul_nonneg hC hε0)))
  have hεε : ε * ε ≤ ε := by
    have := mul_le_mul_of_nonneg_right hε1 hε0
    linarith
  have h3 : C ^ 2 * L * (ε * ε) ≤ C ^ 2 * L * ε :=
    mul_le_mul_of_nonneg_left hεε (mul_nonneg (sq_nonneg C) hL)
  rw [e]
  calc ‖⟪F - Ft, M F'⟫_ℂ + ⟪Ft, M (F' - Ft')⟫_ℂ‖
        ≤ ‖⟪F - Ft, M F'⟫_ℂ‖ + ‖⟪Ft, M (F' - Ft')⟫_ℂ‖ := norm_add_le _ _
    _ ≤ C * ε * (L * C) + (C + C * ε) * (L * (C * ε)) := add_le_add h1 h2
    _ ≤ 3 * C ^ 2 * ε * L := by nlinarith [h3]

theorem boundary_remainder {t b C p q : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (_hq : 0 ≤ q)
    (hpC : t ^ 2 * p ≤ C) (hqC : t ^ 2 * q ≤ C) :
    t ^ b * q * p ≤ C ^ 2 * t ^ (b - 4) := by
  have e1 : t ^ b = t ^ (b - 4) * t ^ (2:ℝ) * t ^ (2:ℝ) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  rw [Real.rpow_two] at e1
  have hC : 0 ≤ C := (mul_nonneg (sq_nonneg t) hp).trans hpC
  have hpos : 0 ≤ t ^ (b - 4) := Real.rpow_nonneg ht.le _
  calc t ^ b * q * p = t ^ (b - 4) * (t ^ 2 * q) * (t ^ 2 * p) := by rw [e1]; ring
    _ ≤ t ^ (b - 4) * C * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left hqC hpos) hpC
          (mul_nonneg (sq_nonneg t) hp) (mul_nonneg hpos hC)
    _ = C ^ 2 * t ^ (b - 4) := by ring

/-- New main step: the full pairing error for two outcomes passing the tests. -/
theorem pair_estimate {t ν r a b C : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hν : 0 < ν)
    (hr : 0 ≤ r) (M : H →L[ℂ] H) (hM : ‖M‖ ≤ t ^ (-a)) (o o' : Outcome X H)
    (hexp : ‖o.Qt o'.Pt - conj ⟪o.Ft, M o'.Ft⟫_ℂ‖ ≤ t ^ b * o.q * o'.p)
    (hW : W t ν r o ≤ C) (hW' : W t ν r o' ≤ C) :
    ‖o.Q o'.P - conj ⟪o.F, M o'.F⟫_ℂ‖
      ≤ C ^ 2 * t ^ (b - 4) + 3 * C ^ 2 * t ^ ν + 3 * C ^ 2 * t ^ (r - a) := by
  obtain ⟨hP, hQ, hF, hdP, hdQ, hdF, hp, hq⟩ := test_bounds ht0 o hW
  obtain ⟨hP', hQ', hF', hdP', hdQ', hdF', hp', hq'⟩ := test_bounds ht0 o' hW'
  have hC : 0 ≤ C := (norm_nonneg _).trans hP
  have hν1 : t ^ ν ≤ 1 := Real.rpow_le_one ht0.le ht1 hν.le
  have hr1 : t ^ r ≤ 1 := Real.rpow_le_one ht0.le ht1 hr
  have hc := center_comparison o.Q o.Qt o'.P o'.Pt hC (Real.rpow_nonneg ht0.le ν) hν1
    hQ hP' hdQ hdP'
  have hh := hilbert_comparison M o.F o.Ft o'.F o'.Ft hC (Real.rpow_nonneg ht0.le r) hr1
    hM hF hF' hdF hdF'
  have hb := boundary_remainder (b := b) ht0 o'.p_nonneg o.q_nonneg hp' hq
  have hmul : t ^ r * t ^ (-a) = t ^ (r - a) := by
    rw [sub_eq_add_neg, Real.rpow_add ht0]
  have hconj : ‖conj ⟪o.Ft, M o'.Ft⟫_ℂ - conj ⟪o.F, M o'.F⟫_ℂ‖
      = ‖⟪o.F, M o'.F⟫_ℂ - ⟪o.Ft, M o'.Ft⟫_ℂ‖ := by
    rw [← map_sub, norm_sub_rev ⟪o.F, M o'.F⟫_ℂ]
    exact RCLike.norm_conj _
  have split : o.Q o'.P - conj ⟪o.F, M o'.F⟫_ℂ
      = (o.Q o'.P - o.Qt o'.Pt) + (o.Qt o'.Pt - conj ⟪o.Ft, M o'.Ft⟫_ℂ)
        + (conj ⟪o.Ft, M o'.Ft⟫_ℂ - conj ⟪o.F, M o'.F⟫_ℂ) := by ring
  have hthree : 3 * C ^ 2 * t ^ r * t ^ (-a) = 3 * C ^ 2 * t ^ (r - a) := by
    rw [← hmul]; ring
  rw [split]
  refine (norm_add3_le' _ _ _).trans ?_
  linarith [hc, hexp, hb, hh, hconj, hthree]

theorem exists_small_t {ν r a b C δ : ℝ} (hν : 0 < ν) (hra : a < r) (hb : 4 < b)
    (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      C ^ 2 * t ^ (b - 4) + 3 * C ^ 2 * t ^ ν + 3 * C ^ 2 * t ^ (r - a) ≤ δ := by
  obtain ⟨e0, he0def⟩ : ∃ e0 : ℝ, e0 = min (b - 4) (min ν (r - a)) := ⟨_, rfl⟩
  have he0 : 0 < e0 := by
    rw [he0def]; exact lt_min (by linarith) (lt_min hν (by linarith))
  have hl1 : e0 ≤ b - 4 := by rw [he0def]; exact min_le_left _ _
  have hl2 : e0 ≤ ν := by rw [he0def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hl3 : e0 ≤ r - a := by
    rw [he0def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hK : 0 < 7 * C ^ 2 + 1 := by have := sq_nonneg C; linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min 1 (δ * (7 * C ^ 2 + 1)⁻¹) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hsdef]; exact lt_min one_pos (mul_pos hδ (inv_pos.mpr hK))
  have hs1 : s ≤ 1 := by rw [hsdef]; exact min_le_left _ _
  have hs2 : s ≤ δ * (7 * C ^ 2 + 1)⁻¹ := by rw [hsdef]; exact min_le_right _ _
  have ht0 : 0 < s ^ (1 / e0) := Real.rpow_pos_of_pos hs0 _
  have ht1 : s ^ (1 / e0) ≤ 1 := Real.rpow_le_one hs0.le hs1 (one_div_pos.mpr he0).le
  have hte : (s ^ (1 / e0)) ^ e0 = s := by
    rw [← Real.rpow_mul hs0.le, one_div_mul_cancel he0.ne', Real.rpow_one]
  refine ⟨s ^ (1 / e0), ht0, ht1, ?_⟩
  have hb' := rpow_exp_antitone ht0 ht1 hl1
  have hν' := rpow_exp_antitone ht0 ht1 hl2
  have hra' := rpow_exp_antitone ht0 ht1 hl3
  have hC2 := sq_nonneg C
  have k1 := mul_le_mul_of_nonneg_left hb' hC2
  have k2 := mul_le_mul_of_nonneg_left hν' (by linarith : (0:ℝ) ≤ 3 * C ^ 2)
  have k3 := mul_le_mul_of_nonneg_left hra' (by linarith : (0:ℝ) ≤ 3 * C ^ 2)
  rw [hte] at k1 k2 k3
  have k4 : (7 * C ^ 2 + 1) * s ≤ (7 * C ^ 2 + 1) * (δ * (7 * C ^ 2 + 1)⁻¹) :=
    mul_le_mul_of_nonneg_left hs2 hK.le
  have k5 : (7 * C ^ 2 + 1) * (δ * (7 * C ^ 2 + 1)⁻¹) = δ := by
    rw [mul_comm δ, ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
  nlinarith [k1, k2, k3, k4, k5, hs0]

/-- Main result (finite-factor Lemma arc:pair, deterministic part): there is a level
`t` and hence an operator `M = Mop t` such that every ordered pair of outcomes
passing the tests `W_t ≤ C` (i.e. `D = W_t / C ≤ 1`) and satisfying the expansion
bound has cross-pairing error at most `δ`. -/
theorem cross_pairing_estimate {ν r a b C δ : ℝ} (hν : 0 < ν) (ha : 0 ≤ a)
    (hra : a < r) (hb : 4 < b) (hδ : 0 < δ) (Mop : ℝ → H →L[ℂ] H)
    (hM : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖Mop t‖ ≤ t ^ (-a)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ o o' : Outcome X H,
      ‖o.Qt o'.Pt - conj ⟪o.Ft, Mop t o'.Ft⟫_ℂ‖ ≤ t ^ b * o.q * o'.p →
      W t ν r o ≤ C → W t ν r o' ≤ C →
      ‖o.Q o'.P - conj ⟪o.F, Mop t o'.F⟫_ℂ‖ ≤ δ := by
  obtain ⟨t, ht0, ht1, hsum⟩ := exists_small_t (C := C) hν hra hb hδ
  refine ⟨t, ht0, ht1, fun o o' hexp hW hW' => ?_⟩
  have h := pair_estimate ht0 ht1 hν (by linarith : (0:ℝ) ≤ r) (Mop t) (hM t ht0 ht1)
    o o' hexp hW hW'
  linarith

end Main

end MQPair

#print axioms MQPair.rms_rescale
#print axioms MQPair.test_bounds
#print axioms MQPair.center_comparison
#print axioms MQPair.hilbert_comparison
#print axioms MQPair.boundary_remainder
#print axioms MQPair.pair_estimate
#print axioms MQPair.exists_small_t
#print axioms MQPair.cross_pairing_estimate
