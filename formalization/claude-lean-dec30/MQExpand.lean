import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MQExpand: the finite expander obstruction (threshold.tex, proof of Theorem 1)

Background that is *not* formalized and is isolated as explicit hypotheses:
* The Poincaré (spectral gap) inequality of a `b`-regular graph with normalized
  spectral gap `γ`, applied coordinatewise to a Hilbert-space valued map:
  `(1/N²) Σ_{u,v} ‖f u - f v‖² ≤ (1/γ) (1/(N b)) Σ_{u ~ v} ‖f u - f v‖²`,
  stated after clearing denominators as `γ b Σ_{u,v} ≤ N Σ_{u~v}`.
* The ball growth bound in a graph of degree `b`: a ball of radius `< R`
  has at most `1 + b + ⋯ + b^(R-1)` vertices.
* The existence of expander families (only used through the hypotheses).
-/

namespace MQExpand

open Finset

/-- The transformed distance profile `w(t) = 2 + log (max 1 t)` (for `t > 0`). -/
noncomputable def w (t : ℝ) : ℝ := 2 + Real.log (max 1 t)

lemma w_ge_two (t : ℝ) : 2 ≤ w t := by
  unfold w
  have := Real.log_nonneg (le_max_left (1 : ℝ) t)
  linarith

/-- Logarithmic divergence of `w` along the integers. -/
theorem w_unbounded (T : ℝ) : ∃ M : ℕ, ∀ r : ℕ, M ≤ r → 2 + T ≤ w r := by
  refine ⟨⌈Real.exp T⌉₊, fun r hr => ?_⟩
  have h1 : Real.exp T ≤ (r : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hr)
  have h2 : (r : ℝ) ≤ max 1 (r : ℝ) := le_max_right _ _
  have h3 : T ≤ Real.log (max 1 (r : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos T) (le_trans h1 h2)
    rwa [Real.log_exp] at this
  unfold w
  linarith

/-- Geometric ball bound: `1 + b + ⋯ + b^(R-1) < b^R` for `b ≥ 2`. -/
theorem geom_sum_lt (b R : ℕ) (hb : 2 ≤ b) :
    ∑ i ∈ Finset.range R, b ^ i < b ^ R := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [ih, Nat.mul_le_mul_left (b ^ n) hb]

/-- If `b^(2R) ≤ N` (i.e. `R ≤ ½ log_b N`) and `N ≥ 4` then `2 b^R ≤ N`. -/
theorem two_pow_le (b R N : ℕ) (hx : (b ^ R) ^ 2 ≤ N) (h4 : 4 ≤ N) :
    2 * b ^ R ≤ N := by
  generalize hy : b ^ R = x at hx ⊢
  rcases Nat.lt_or_ge x 2 with h | h
  · have : x ≤ 1 := by omega
    linarith
  · nlinarith [hx, h]

/-- Count of far pairs: if every ball of radius `< R` has at most `K` points and
`2K ≤ N = |V|`, then at least half of the ordered pairs are at distance `≥ R`. -/
theorem far_pairs_of_ball_bound {V : Type*} [Fintype V] (d : V → V → ℕ)
    (N R K : ℕ) (hN : Fintype.card V = N)
    (hball : ∀ u, (Finset.univ.filter (fun v => d u v < R)).card ≤ K)
    (hK : 2 * K ≤ N) :
    N ^ 2 ≤ 2 * ∑ u, (Finset.univ.filter (fun v => R ≤ d u v)).card := by
  classical
  have hper : ∀ u, N ≤ (Finset.univ.filter (fun v => R ≤ d u v)).card + K := by
    intro u
    have hsub : (Finset.univ : Finset V) ⊆
        Finset.univ.filter (fun v => R ≤ d u v) ∪
          Finset.univ.filter (fun v => d u v < R) := by
      intro v _
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : R ≤ d u v
      · exact Or.inl ⟨Finset.mem_univ _, h⟩
      · exact Or.inr ⟨Finset.mem_univ _, by omega⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Finset.univ.filter (fun v => R ≤ d u v))
      (Finset.univ.filter (fun v => d u v < R))
    rw [Finset.card_univ, hN] at h1
    have h3 := hball u
    omega
  have hs : ∑ _u : V, N ≤
      ∑ u : V, ((Finset.univ.filter (fun v => R ≤ d u v)).card + K) :=
    Finset.sum_le_sum (fun u _ => hper u)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    hN, smul_eq_mul, smul_eq_mul] at hs
  have hm : N * (2 * K) ≤ N * N := Nat.mul_le_mul_left N hK
  nlinarith [hs, hm]

/-- Finite expander obstruction (scope: one finite `b`-regular graph `V` with vertex
count `N`, map `f` into a real inner product space). Hypotheses: edge steps bounded
by `2λ`, the Poincaré inequality with normalized gap `γ` (hypothesis), at least half
of the ordered pairs at distance `≥ R`, and the threshold lower bound
`thr ≤ D ‖f u - f v‖` on those far pairs. Conclusion: `γ thr² ≤ 8 D² λ²`. -/
theorem expander_threshold_bound
    {V : Type*} [Fintype V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (adj : V → V → Prop) [DecidableRel adj] (d : V → V → ℕ)
    (f : V → E) (N b R : ℕ) (γ lam D thr : ℝ)
    (hN : Fintype.card V = N) (hNpos : 0 < N) (hb : 0 < b) (hγ : 0 < γ)
    (hthr0 : 0 ≤ thr)
    (hdeg : ∀ u, (Finset.univ.filter (adj u)).card = b)
    (hedge : ∀ u v, adj u v → ‖f u - f v‖ ≤ 2 * lam)
    (hpoinc : γ * (b : ℝ) * (∑ u, ∑ v, ‖f u - f v‖ ^ 2) ≤
      (N : ℝ) * ∑ u, ∑ v ∈ Finset.univ.filter (adj u), ‖f u - f v‖ ^ 2)
    (hfar : N ^ 2 ≤ 2 * ∑ u, (Finset.univ.filter (fun v => R ≤ d u v)).card)
    (hthr : ∀ u v, R ≤ d u v → thr ≤ D * ‖f u - f v‖) :
    γ * thr ^ 2 ≤ 8 * D ^ 2 * lam ^ 2 := by
  have hC : (∑ u, ∑ v ∈ Finset.univ.filter (adj u), ‖f u - f v‖ ^ 2) ≤
      (N : ℝ) * b * (2 * lam) ^ 2 := by
    calc (∑ u, ∑ v ∈ Finset.univ.filter (adj u), ‖f u - f v‖ ^ 2)
        ≤ ∑ _u : V, (b : ℝ) * (2 * lam) ^ 2 := by
          apply Finset.sum_le_sum
          intro u _
          calc (∑ v ∈ Finset.univ.filter (adj u), ‖f u - f v‖ ^ 2)
              ≤ ∑ _v ∈ Finset.univ.filter (adj u), (2 * lam) ^ 2 := by
                apply Finset.sum_le_sum
                intro v hv
                have hav : adj u v := (Finset.mem_filter.mp hv).2
                have h := hedge u v hav
                have h0 := norm_nonneg (f u - f v)
                nlinarith [mul_le_mul h h h0 (le_trans h0 h)]
            _ = (b : ℝ) * (2 * lam) ^ 2 := by
                rw [Finset.sum_const, hdeg u, nsmul_eq_mul]
      _ = (N : ℝ) * b * (2 * lam) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, hN, nsmul_eq_mul]; ring
  have hA : ∑ u, ((Finset.univ.filter (fun v => R ≤ d u v)).card : ℝ) * thr ^ 2 ≤
      D ^ 2 * ∑ u, ∑ v, ‖f u - f v‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    calc ((Finset.univ.filter (fun v => R ≤ d u v)).card : ℝ) * thr ^ 2
        = ∑ _v ∈ Finset.univ.filter (fun v => R ≤ d u v), thr ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v => R ≤ d u v), D ^ 2 * ‖f u - f v‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro v hv
          have h := hthr u v (Finset.mem_filter.mp hv).2
          nlinarith [mul_le_mul h h hthr0 (le_trans hthr0 h)]
      _ ≤ ∑ v, D ^ 2 * ‖f u - f v‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro v _ _
          exact mul_nonneg (sq_nonneg D) (sq_nonneg _)
      _ = D ^ 2 * ∑ v, ‖f u - f v‖ ^ 2 := by rw [Finset.mul_sum]
  have hA' : (∑ u, ((Finset.univ.filter (fun v => R ≤ d u v)).card : ℝ)) * thr ^ 2 ≤
      D ^ 2 * ∑ u, ∑ v, ‖f u - f v‖ ^ 2 := by
    rw [Finset.sum_mul]; exact hA
  have hF : (N : ℝ) ^ 2 ≤
      2 * ∑ u, ((Finset.univ.filter (fun v => R ≤ d u v)).card : ℝ) := by
    exact_mod_cast hfar
  have hγb : 0 ≤ γ * (b : ℝ) := mul_nonneg hγ.le (Nat.cast_nonneg b)
  have h1 : γ * (b : ℝ) * ((N : ℝ) ^ 2 * thr ^ 2) ≤ γ * (b : ℝ) *
      (2 * ((∑ u, ((Finset.univ.filter (fun v => R ≤ d u v)).card : ℝ)) * thr ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hγb
    have := mul_le_mul_of_nonneg_right hF (sq_nonneg thr)
    linarith
  have h2 : γ * (b : ℝ) *
      (2 * ((∑ u, ((Finset.univ.filter (fun v => R ≤ d u v)).card : ℝ)) * thr ^ 2)) ≤
      γ * (b : ℝ) * (2 * (D ^ 2 * ∑ u, ∑ v, ‖f u - f v‖ ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hγb
    linarith
  have h3 := mul_le_mul_of_nonneg_left hpoinc (sq_nonneg D)
  have h4 : D ^ 2 * ((N : ℝ) * ∑ u, ∑ v ∈ Finset.univ.filter (adj u), ‖f u - f v‖ ^ 2) ≤
      D ^ 2 * ((N : ℝ) * ((N : ℝ) * b * (2 * lam) ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg N))
      (sq_nonneg D)
  have key : ((N : ℝ) ^ 2 * b) * (γ * thr ^ 2) ≤ ((N : ℝ) ^ 2 * b) * (8 * D ^ 2 * lam ^ 2) := by
    linarith
  have hpos : 0 < (N : ℝ) ^ 2 * b :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hNpos) 2) (Nat.cast_pos.mpr hb)
  exact le_of_mul_le_mul_left key hpos

/-- Concrete contradiction (scope: a family of finite `b`-regular graphs `V k`,
`b ≥ 2`, with graph metrics `d k`, a uniform spectral gap `γ > 0` given through the
Poincaré hypothesis, ball growth bound, sizes `N k ≥ 4` with `b^(2 R_k) ≤ N_k`,
radii `R k` unbounded, maps `f k` into one Hilbert space with edge steps `≤ 2 λ_k`,
and a uniform threshold constant `D`: far pairs (`d ≥ R_k`) are sent at distance
`≥ λ_k w(R_k) / D`). Such a uniform `D` cannot exist, because
`D² ≥ (γ/8) w(R_k)² ≥ (γ/8)(2 + log R_k)² → ∞`. -/
theorem no_uniform_threshold
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : ℕ → Type) [∀ k, Fintype (V k)]
    (adj : ∀ k, V k → V k → Prop) [∀ k, DecidableRel (adj k)]
    (d : ∀ k, V k → V k → ℕ) (f : ∀ k, V k → E)
    (N R : ℕ → ℕ) (b : ℕ) (γ D : ℝ) (lam : ℕ → ℝ)
    (hb : 2 ≤ b) (hγ : 0 < γ) (hlam : ∀ k, 0 < lam k)
    (hN : ∀ k, Fintype.card (V k) = N k) (h4 : ∀ k, 4 ≤ N k)
    (hsize : ∀ k, (b ^ (R k)) ^ 2 ≤ N k)
    (hdeg : ∀ k u, (Finset.univ.filter (adj k u)).card = b)
    (hball : ∀ k u, (Finset.univ.filter (fun v => d k u v < R k)).card ≤
      ∑ i ∈ Finset.range (R k), b ^ i)
    (hedge : ∀ k u v, adj k u v → ‖f k u - f k v‖ ≤ 2 * lam k)
    (hpoinc : ∀ k, γ * (b : ℝ) * (∑ u, ∑ v, ‖f k u - f k v‖ ^ 2) ≤
      (N k : ℝ) * ∑ u, ∑ v ∈ Finset.univ.filter (adj k u), ‖f k u - f k v‖ ^ 2)
    (hthr : ∀ k u v, R k ≤ d k u v → lam k * w (R k) ≤ D * ‖f k u - f k v‖)
    (hR : ∀ M : ℕ, ∃ k, M ≤ R k) : False := by
  have hbound : ∀ k, γ * w (R k) ^ 2 ≤ 8 * D ^ 2 := by
    intro k
    have hw0 : 0 ≤ w (R k) := le_trans (by norm_num) (w_ge_two _)
    have hK : 2 * (∑ i ∈ Finset.range (R k), b ^ i) ≤ N k := by
      have e1 := geom_sum_lt b (R k) hb
      have e2 := two_pow_le b (R k) (N k) (hsize k) (h4 k)
      omega
    have hfar := far_pairs_of_ball_bound (d k) (N k) (R k)
      (∑ i ∈ Finset.range (R k), b ^ i) (hN k) (hball k) hK
    have hNk := h4 k
    have hmain := expander_threshold_bound (adj k) (d k) (f k) (N k) b (R k) γ (lam k) D
      (lam k * w (R k)) (hN k) (by omega) (by omega) hγ
      (mul_nonneg (hlam k).le hw0) (hdeg k) (hedge k) (hpoinc k) hfar (hthr k)
    have hl : 0 < lam k ^ 2 := pow_pos (hlam k) 2
    have hh : lam k ^ 2 * (γ * w (R k) ^ 2) ≤ lam k ^ 2 * (8 * D ^ 2) := by
      nlinarith [hmain]
    exact le_of_mul_le_mul_left hh hl
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 8 * D ^ 2 / γ := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hTdef]; exact div_nonneg (by nlinarith [sq_nonneg D]) hγ.le
  have hT : γ * T = 8 * D ^ 2 := by
    rw [hTdef]
    field_simp
  obtain ⟨M, hM⟩ := w_unbounded T
  obtain ⟨k, hk⟩ := hR M
  have hw := hM (R k) hk
  have hwpos : (0 : ℝ) ≤ w (R k) := by linarith
  have h1 : (2 + T) ^ 2 ≤ w (R k) ^ 2 := by
    nlinarith [mul_le_mul hw hw (by linarith : (0 : ℝ) ≤ 2 + T) hwpos]
  have h2 : T < (2 + T) ^ 2 := by nlinarith
  have h3 : γ * T < γ * w (R k) ^ 2 := mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 h1) hγ
  have := hbound k
  linarith

end MQExpand

-- Principal results: finite far-pair count, finite spectral obstruction, family contradiction.
#print axioms MQExpand.far_pairs_of_ball_bound
#print axioms MQExpand.expander_threshold_bound
#print axioms MQExpand.no_uniform_threshold
