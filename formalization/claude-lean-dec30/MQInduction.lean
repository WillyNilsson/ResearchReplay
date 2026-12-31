import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# MQInduction: the simultaneous two-cut exponential estimate

Abstract finite model of the truncated induction (2) of the manuscript:
`E_v[B^2 exp(θ Δ/(K l)) 1_{≤ m jumps}] ≤ 3 E_v B` with `θ = 1/256`, `δ = 1/64`,
`s = 16 K l`.

Background deliberately isolated as hypotheses (fields of `TwoCut`), not proved here:
* `hsplit`: the reversibility / unique-concatenation identity
  `E_v[1_succ B_left B_right F(P_mid)] = E_w F` (Q, Section 3), as a weighted-sum identity
  for every nonnegative `F`;
* `hone`: estimate (1), `E_v[B 1_{Δ ≥ s}] ≤ 2δ E_v B` (Q's change of measure and
  starting-leaf argument);
* geometric facts of the cutting: diameter bounds on failure / success, the event
  inclusion `success → Δ ≥ s`, additivity of the normalized penalty `Q = (V/l)^p`, and
  the middle piece having at least two fewer jumps.
The recurrence itself is *derived*, not assumed.
-/

namespace MQInduction

/-- Elementary bound: `exp(33/128) ≤ 128/95`. -/
theorem exp_33_le : Real.exp (33/128 : ℝ) ≤ 128/95 := by
  have h := Real.add_one_le_exp (-(33/128 : ℝ))
  rw [Real.exp_neg] at h
  have hpos := Real.exp_pos (33/128 : ℝ)
  have hm : Real.exp (33/128) * (Real.exp (33/128))⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  nlinarith [mul_le_mul_of_nonneg_left h hpos.le]

theorem exp_33_le_two : Real.exp (33/128 : ℝ) ≤ 2 :=
  le_trans exp_33_le (by norm_num)

/-- `1/4 + 1/128 < log 2`. -/
theorem log_two_gt : (1/4 + 1/128 : ℝ) < Real.log 2 := by
  by_contra h
  have h' := not_lt.mp h
  have h2 := Real.exp_le_exp.mpr h'
  rw [Real.exp_log (by norm_num)] at h2
  have h3 := exp_33_le
  have e : Real.exp (1/4 + 1/128 : ℝ) = Real.exp (33/128) := by norm_num
  linarith

/-- Scope: the elementary exponential estimate of the manuscript,
`4θs/(Kl) + 2θx/K − x^p/2 ≤ 1/4 + 1/128` for `x ≥ 0`, `K ≥ 1`, `p ≥ 1`, `θ = 1/256`,
`s = 16Kl`, proved via `x^p ≥ x` for `x ≥ 1`. -/
theorem exp_estimate (K l pe x : ℝ) (hK : 1 ≤ K) (hl : 0 < l) (hp : 1 ≤ pe) (hx : 0 ≤ x) :
    4 * (1/256) * (16 * K * l) / (K * l) + 2 * (1/256) * x / K - x ^ pe / 2
      ≤ 1/4 + 1/128 := by
  have hKpos : 0 < K := by linarith
  have hKl : 0 < K * l := mul_pos hKpos hl
  have h1 : 4 * (1/256) * (16 * K * l) / (K * l) = 1/4 := by
    rw [div_eq_iff hKl.ne']; ring
  have h2 : 2 * (1/256) * x / K ≤ x / 128 := by
    have e : 2 * (1/256) * x / K = (x / 128) / K := by ring
    rw [e]; exact div_le_self (by linarith) hK
  have h3 : x / 128 - x ^ pe / 2 ≤ 1/128 := by
    by_cases h : x ≤ 1
    · have := Real.rpow_nonneg hx pe
      linarith
    · have h' : 1 < x := not_le.mp h
      have h4 : x ≤ x ^ pe := by
        have := Real.rpow_le_rpow_of_exponent_le (le_of_lt h') hp
        rwa [Real.rpow_one] at this
      linarith
  linarith

/-- Pointwise failure estimate: if `d ≤ 4s + 2j` and `(j/l)^p ≤ q` then
`B^2 exp(θ d/(Kl)) ≤ 2 B` with `B = exp(-q/2)`. -/
theorem fail_point (K l pe q d j : ℝ) (hK : 1 ≤ K) (hl : 0 < l) (hp : 1 ≤ pe)
    (hj : 0 ≤ j) (hq : (j / l) ^ pe ≤ q) (hd : d ≤ 4 * (16 * K * l) + 2 * j) :
    Real.exp (-q / 2) ^ 2 * Real.exp ((1/256) * d / (K * l)) ≤ 2 * Real.exp (-q / 2) := by
  have hKpos : 0 < K := by linarith
  have hKl : 0 < K * l := mul_pos hKpos hl
  have hx : 0 ≤ j / l := div_nonneg hj hl.le
  have hE := exp_estimate K l pe (j / l) hK hl hp hx
  have heq : (4 * (16 * K * l) + 2 * j) * ((1/256) / (K * l))
      = 4 * (1/256) * (16 * K * l) / (K * l) + 2 * (1/256) * (j / l) / K := by ring
  have hc : 0 ≤ (1/256 : ℝ) / (K * l) := div_nonneg (by norm_num) hKl.le
  have h2 : (1/256) * d / (K * l) ≤ (4 * (16 * K * l) + 2 * j) * ((1/256) / (K * l)) := by
    have e : (1/256 : ℝ) * d / (K * l) = d * ((1/256) / (K * l)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hd hc
  have hexp : -q / 2 + (1/256) * d / (K * l) ≤ 33/128 := by linarith
  have h3 : Real.exp (-q / 2 + (1/256) * d / (K * l)) ≤ 2 :=
    le_trans (Real.exp_le_exp.mpr hexp) exp_33_le_two
  calc Real.exp (-q / 2) ^ 2 * Real.exp ((1/256) * d / (K * l))
      = Real.exp (-q / 2) * Real.exp (-q / 2 + (1/256) * d / (K * l)) := by
        rw [sq, mul_assoc, ← Real.exp_add]
    _ ≤ Real.exp (-q / 2) * 2 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 2 * Real.exp (-q / 2) := by ring

/-- Pointwise success estimate: keep `B` on the outer pieces and `B^2` in the middle. -/
theorem succ_point (K l pe qL qM qR d dM jo : ℝ) (hK : 1 ≤ K) (hl : 0 < l) (hp : 1 ≤ pe)
    (hjo : 0 ≤ jo) (hq : (jo / l) ^ pe ≤ qL + qR)
    (hd : d ≤ 4 * (16 * K * l) + 2 * jo + dM) :
    Real.exp (-(qL + qM + qR) / 2) ^ 2 * Real.exp ((1/256) * d / (K * l))
      ≤ 2 * (Real.exp (-qL / 2) * Real.exp (-qR / 2))
        * (Real.exp (-qM / 2) ^ 2 * Real.exp ((1/256) * dM / (K * l))) := by
  have hA := fail_point K l pe (qL + qR) (d - dM) jo hK hl hp hjo hq (by linarith)
  have key : Real.exp (-(qL + qM + qR) / 2) ^ 2 * Real.exp ((1/256) * d / (K * l))
      = (Real.exp (-(qL + qR) / 2) ^ 2 * Real.exp ((1/256) * (d - dM) / (K * l)))
        * (Real.exp (-qM / 2) ^ 2 * Real.exp ((1/256) * dM / (K * l))) := by
    simp only [sq, ← Real.exp_add]
    congr 1
    ring
  have key2 : Real.exp (-(qL + qR) / 2) = Real.exp (-qL / 2) * Real.exp (-qR / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hM : 0 ≤ Real.exp (-qM / 2) ^ 2 * Real.exp ((1/256) * dM / (K * l)) :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  calc Real.exp (-(qL + qM + qR) / 2) ^ 2 * Real.exp ((1/256) * d / (K * l))
      = (Real.exp (-(qL + qR) / 2) ^ 2 * Real.exp ((1/256) * (d - dM) / (K * l)))
        * (Real.exp (-qM / 2) ^ 2 * Real.exp ((1/256) * dM / (K * l))) := key
    _ ≤ (2 * Real.exp (-(qL + qR) / 2))
        * (Real.exp (-qM / 2) ^ 2 * Real.exp ((1/256) * dM / (K * l))) :=
        mul_le_mul_of_nonneg_right hA hM
    _ = 2 * (Real.exp (-qL / 2) * Real.exp (-qR / 2))
        * (Real.exp (-qM / 2) ^ 2 * Real.exp ((1/256) * dM / (K * l))) := by rw [key2]

/-- Finite model of truncated path weights with the two-cut splitting.
`Q p` is the normalized penalty `(V/l)^p`, so `B = exp(-Q/2)`; `s = 16 K l`. -/
structure TwoCut (S Path : Type*) where
  Ω : Finset Path
  st : Path → S
  en : Path → S
  μ : Path → ℝ
  nj : Path → ℕ
  Q : Path → ℝ
  Δ : Path → ℝ
  J : Path → ℝ
  Jo : Path → ℝ
  succ : Path → Bool
  left : Path → Path
  mid : Path → Path
  right : Path → Path
  K : ℝ
  l : ℝ
  pe : ℝ
  w : (S → ℝ) → S → ℝ
  hμ : ∀ p, 0 ≤ μ p
  hK : 1 ≤ K
  hl : 0 < l
  hp : 1 ≤ pe
  hJ : ∀ p, 0 ≤ J p
  /-- the largest jump is bounded by the penalty: `(J/l)^p ≤ (V/l)^p` -/
  hJQ : ∀ p, (J p / l) ^ pe ≤ Q p
  hJo : ∀ p, 0 ≤ Jo p
  hJoQ : ∀ p, succ p = true → (Jo p / l) ^ pe ≤ Q (left p) + Q (right p)
  /-- multiplication of the jump penalties on a successful split -/
  hQadd : ∀ p, succ p = true → Q p = Q (left p) + Q (mid p) + Q (right p)
  hnj : ∀ p, succ p = true → nj (mid p) + 2 ≤ nj p
  /-- failed cuts: `Δ ≤ 4s + 2J` -/
  hfail : ∀ p, succ p = false → Δ p ≤ 4 * (16 * K * l) + 2 * J p
  /-- successful cuts: `Δ ≤ 4s + 2 J_outer + Δ_mid` -/
  hsuccDiam : ∀ p, succ p = true → Δ p ≤ 4 * (16 * K * l) + 2 * Jo p + Δ (mid p)
  /-- event inclusion: success forces `Δ ≥ s` -/
  hcut : ∀ p, succ p = true → 16 * K * l ≤ Δ p
  hw : ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → ∀ i, 0 ≤ w v i
  /-- splitting identity (reversibility and unique concatenation, outside scope) -/
  hsplit : ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → ∀ F : Path → ℝ, (∀ q, 0 ≤ F q) →
    ∑ p ∈ Ω, (if succ p then μ p * v (st p) * v (en p)
        * (Real.exp (-Q (left p) / 2) * Real.exp (-Q (right p) / 2)) * F (mid p) else 0)
      = ∑ q ∈ Ω, μ q * w v (st q) * w v (en q) * F q
  /-- estimate (1) with `δ = 1/64` (outside scope) -/
  hone : ∀ v : S → ℝ, (∀ i, 0 ≤ v i) →
    ∑ p ∈ Ω, (if 16 * K * l ≤ Δ p then μ p * v (st p) * v (en p) * Real.exp (-Q p / 2)
        else 0)
      ≤ (2 * (1/64)) * ∑ p ∈ Ω, μ p * v (st p) * v (en p) * Real.exp (-Q p / 2)

namespace TwoCut

variable {S Path : Type*} (M : TwoCut S Path)

noncomputable def B (p : Path) : ℝ := Real.exp (-M.Q p / 2)

noncomputable def G (p : Path) : ℝ :=
  M.B p ^ 2 * Real.exp ((1/256) * M.Δ p / (M.K * M.l))

/-- Unnormalized `E_v F`. -/
noncomputable def E (v : S → ℝ) (F : Path → ℝ) : ℝ :=
  ∑ p ∈ M.Ω, M.μ p * v (M.st p) * v (M.en p) * F p

/-- Truncated left side of (2): lists with at most `m` jumps. -/
noncomputable def T (m : ℕ) (v : S → ℝ) : ℝ :=
  M.E v (fun q => if M.nj q ≤ m then M.G q else 0)

noncomputable def failCost (m : ℕ) (v : S → ℝ) : ℝ :=
  ∑ p ∈ M.Ω, M.μ p * v (M.st p) * v (M.en p)
    * (if M.nj p ≤ m ∧ M.succ p = false then M.G p else 0)

noncomputable def succCost (m : ℕ) (v : S → ℝ) : ℝ :=
  ∑ p ∈ M.Ω, M.μ p * v (M.st p) * v (M.en p)
    * (if M.nj p ≤ m ∧ M.succ p = true then M.G p else 0)

theorem B_pos (p : Path) : 0 < M.B p := Real.exp_pos _

theorem G_nonneg (p : Path) : 0 ≤ M.G p := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem wt_nonneg (v : S → ℝ) (hv : ∀ i, 0 ≤ v i) (p : Path) :
    0 ≤ M.μ p * v (M.st p) * v (M.en p) :=
  mul_nonneg (mul_nonneg (M.hμ p) (hv _)) (hv _)

theorem fail_point' (p : Path) (h : M.succ p = false) : M.G p ≤ 2 * M.B p := by
  unfold TwoCut.G TwoCut.B
  exact fail_point M.K M.l M.pe (M.Q p) (M.Δ p) (M.J p) M.hK M.hl M.hp (M.hJ p)
    (M.hJQ p) (M.hfail p h)

theorem succ_point' (p : Path) (h : M.succ p = true) :
    M.G p ≤ 2 * (M.B (M.left p) * M.B (M.right p)) * M.G (M.mid p) := by
  unfold TwoCut.G TwoCut.B
  rw [M.hQadd p h]
  exact succ_point M.K M.l M.pe (M.Q (M.left p)) (M.Q (M.mid p)) (M.Q (M.right p))
    (M.Δ p) (M.Δ (M.mid p)) (M.Jo p) M.hK M.hl M.hp (M.hJo p) (M.hJoQ p h)
    (M.hsuccDiam p h)

theorem T_eq (m : ℕ) (v : S → ℝ) : M.T m v = M.failCost m v + M.succCost m v := by
  unfold TwoCut.T TwoCut.E TwoCut.failCost TwoCut.succCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h1 : M.nj p ≤ m <;> cases h2 : M.succ p <;> simp [h1]

/-- Failed cost `≤ 2 E_v B` (includes the base case). -/
theorem failCost_le (m : ℕ) (v : S → ℝ) (hv : ∀ i, 0 ≤ v i) :
    M.failCost m v ≤ 2 * M.E v M.B := by
  unfold TwoCut.failCost TwoCut.E
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hw := M.wt_nonneg v hv p
  have hB := (M.B_pos p).le
  split_ifs with h
  · have hf := M.fail_point' p h.2
    nlinarith [mul_le_mul_of_nonneg_left hf hw]
  · rw [mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg hw hB)

/-- Successful cost `≤ 2 T_{m-2}(w)` at the new vector `w`. -/
theorem succCost_le (m : ℕ) (v : S → ℝ) (hv : ∀ i, 0 ≤ v i) :
    M.succCost m v ≤ 2 * M.T (m - 2) (M.w v) := by
  have hF : ∀ q, 0 ≤ (if M.nj q ≤ m - 2 then M.G q else 0) := fun q => by
    split_ifs
    exacts [M.G_nonneg q, le_refl 0]
  have hs := M.hsplit v hv (fun q => if M.nj q ≤ m - 2 then M.G q else 0) hF
  have hT : M.T (m - 2) (M.w v) = ∑ p ∈ M.Ω, (if M.succ p then
      M.μ p * v (M.st p) * v (M.en p) * (M.B (M.left p) * M.B (M.right p))
        * (if M.nj (M.mid p) ≤ m - 2 then M.G (M.mid p) else 0) else 0) := hs.symm
  rw [hT]
  unfold TwoCut.succCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hw := M.wt_nonneg v hv p
  by_cases h2 : M.succ p = true
  · by_cases h1 : M.nj p ≤ m
    · have hm : M.nj (M.mid p) ≤ m - 2 := by
        have := M.hnj p h2
        omega
      have hc : M.nj p ≤ m ∧ M.succ p = true := ⟨h1, h2⟩
      rw [if_pos hc, if_pos h2, if_pos hm]
      have hsp := M.succ_point' p h2
      nlinarith [mul_le_mul_of_nonneg_left hsp hw]
    · have hn : ¬ (M.nj p ≤ m ∧ M.succ p = true) := fun h => h1 h.1
      rw [if_neg hn, if_pos h2, mul_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hw
        (mul_nonneg (M.B_pos _).le (M.B_pos _).le)) (hF (M.mid p)))
  · have hn : ¬ (M.nj p ≤ m ∧ M.succ p = true) := fun h => h2 h.2
    rw [if_neg hn, if_neg h2]
    simp

/-- `E_w B ≤ 2δ E_v B` from the event inclusion and (1). -/
theorem Ew_le (v : S → ℝ) (hv : ∀ i, 0 ≤ v i) :
    M.E (M.w v) M.B ≤ (2 * (1/64)) * M.E v M.B := by
  have hs := M.hsplit v hv M.B (fun q => (M.B_pos q).le)
  have h1 : M.E (M.w v) M.B = ∑ p ∈ M.Ω, (if M.succ p then
      M.μ p * v (M.st p) * v (M.en p) * (M.B (M.left p) * M.B (M.right p))
        * M.B (M.mid p) else 0) := hs.symm
  rw [h1]
  refine le_trans ?_ (M.hone v hv)
  apply Finset.sum_le_sum
  intro p _
  by_cases h2 : M.succ p = true
  · rw [if_pos h2, if_pos (M.hcut p h2)]
    have hBB : M.B (M.left p) * M.B (M.right p) * M.B (M.mid p) = M.B p := by
      unfold TwoCut.B
      rw [M.hQadd p h2, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc M.μ p * v (M.st p) * v (M.en p) * (M.B (M.left p) * M.B (M.right p))
          * M.B (M.mid p)
        = M.μ p * v (M.st p) * v (M.en p)
          * (M.B (M.left p) * M.B (M.right p) * M.B (M.mid p)) := by ring
      _ = M.μ p * v (M.st p) * v (M.en p) * M.B p := by rw [hBB]
      _ ≤ _ := le_refl _
  · rw [if_neg h2]
    split_ifs
    · exact mul_nonneg (M.wt_nonneg v hv p) (Real.exp_pos _).le
    · exact le_refl 0

/-- Scope: the truncated estimate (2), `T_m(v) ≤ 3 E_v B`, by strong induction on the
jump bound `m`, simultaneously for all nonnegative endpoint vectors `v` (base case
`m < 2` included: there the successful part vanishes). -/
theorem T_le (m : ℕ) : ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → M.T m v ≤ 3 * M.E v M.B := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hv
    have hEv : 0 ≤ M.E v M.B :=
      Finset.sum_nonneg (fun p _ => mul_nonneg (M.wt_nonneg v hv p) (M.B_pos p).le)
    rw [M.T_eq m v]
    have hf := M.failCost_le m v hv
    by_cases hm : 2 ≤ m
    · have hs := M.succCost_le m v hv
      have hih := ih (m - 2) (by omega) (M.w v) (M.hw v hv)
      have hE := M.Ew_le v hv
      linarith
    · have h0 : M.succCost m v = 0 := by
        unfold TwoCut.succCost
        apply Finset.sum_eq_zero
        intro p _
        have hn : ¬ (M.nj p ≤ m ∧ M.succ p = true) := by
          rintro ⟨h1, h2⟩
          have := M.hnj p h2
          omega
        rw [if_neg hn, mul_zero]
      linarith

/-- Scope: the untruncated estimate (2) on the finite family (truncation at the maximal
jump count replaces monotone convergence). -/
theorem full_bound (v : S → ℝ) (hv : ∀ i, 0 ≤ v i) :
    M.E v M.G ≤ 3 * M.E v M.B := by
  have h := M.T_le (M.Ω.sup M.nj) v hv
  have heq : M.T (M.Ω.sup M.nj) v = M.E v M.G := by
    unfold TwoCut.T TwoCut.E
    apply Finset.sum_congr rfl
    intro p hp
    simp [Finset.le_sup (f := M.nj) hp]
  rw [← heq]
  exact h

end TwoCut

end MQInduction

#print axioms MQInduction.exp_estimate
#print axioms MQInduction.log_two_gt
#print axioms MQInduction.TwoCut.failCost_le
#print axioms MQInduction.TwoCut.succCost_le
#print axioms MQInduction.TwoCut.Ew_le
#print axioms MQInduction.TwoCut.T_le
#print axioms MQInduction.TwoCut.full_bound
