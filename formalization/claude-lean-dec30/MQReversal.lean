-- MQReversal: reversing a near equality (Nilsson), the quantitative-gap step.
--
-- Manuscript statement (Lemma "gap"):
--   Suppose X ≠ 0 is uniformly convex and D_X(s) ≤ b < 1. For 0 < t < 1 and
--   any positive integer k with t^(2k) ≤ s,
--       D_X(t) ≤ 1 - δ((1-b)/k),
--   where δ = δ_{ℓ₂(X)} is the modulus of uniform convexity defined using
--   the closed unit ball.
--
-- What is formalized here, with complete proofs:
--   1. `modulus F ε`. This is the concrete modulus of convexity of a real
--      normed space F on the closed unit ball:
--        δ_F(ε) = inf { 1 - ‖(u+w)/2‖ : ‖u‖ ≤ 1, ‖w‖ ≤ 1, ‖u-w‖ ≥ ε }.
--      The theorem `midpoint_le` proves the defining midpoint inequality.
--   2. `norm_pow_apply_le` and `norm_sub_pow_le`. For a contraction R we have
--      ‖R^k z‖ ≤ ‖z‖. The telescoping bound is ‖x - R^k x‖ ≤ k ‖x - R x‖.
--   3. `lift_mid` and `lift_diff`. These are the two lift inequalities.
--      They hold for abstract maps U, V and contractive "adjoints" W (= V*)
--      and Z (= U*) with V*V = I, V*U = T, U*U = I, U*V = T*, and R = T*T:
--        ‖T x‖ ≤ ‖(U x + V T x)/2‖   and   ‖x - R x‖ ≤ ‖U x - V T x‖.
--   4. `gap_core` and `gap_of_lifts`. They derive the quantitative gap
--        ‖T x‖ ≤ 1 - δ_F((1-b)/k)
--      for unit x, assuming ‖R^k‖ ≤ b and that the lifts land in the unit ball.
--
-- Missing bridges (not formalized):
--   (a) The concrete construction of U, V from the matrix T via the positive
--       vectors a, b' (Neumann series), and the verification of U*U = V*V = I
--       and V*U = T on ℓ₂^n(X).
--   (b) The passage from the scalar bounds ‖R^k‖ ≤ t^(2k) ≤ s and
--       ‖R^k‖_reg ≤ 1 to the amplified bound ‖R^k‖ ≤ b via D_X(s) ≤ b.
--   (c) Positivity of δ_{ℓ₂(X)} for uniformly convex X.
--   (d) Taking the supremum over T and x to obtain the bound on D_X(t).
-- The hypotheses of `gap_of_lifts` are exactly the outputs of (a) and (b).
-- None of them contains the conclusion.

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MQReversal

/-- The set whose infimum is the modulus of convexity on the closed unit ball. -/
def modulusSet (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ) : Set ℝ :=
  {r | ∃ u w : F, ‖u‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ ε ≤ ‖u - w‖ ∧ r = 1 - ‖(1/2 : ℝ) • (u + w)‖}

/-- Modulus of uniform convexity δ_F(ε), defined using the closed unit ball. -/
noncomputable def modulus (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ) : ℝ :=
  sInf (modulusSet F ε)

theorem modulusSet_bddBelow (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ) :
    BddBelow (modulusSet F ε) := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, w, hu, hw, -, rfl⟩
  rw [norm_smul_of_nonneg (by linarith : (0:ℝ) ≤ 1/2)]
  have := norm_add_le u w
  linarith

/-- Defining midpoint inequality of the modulus of convexity. -/
theorem midpoint_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ε : ℝ}
    (u w : F) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hε : ε ≤ ‖u - w‖) :
    ‖(1/2 : ℝ) • (u + w)‖ ≤ 1 - modulus F ε := by
  have hmem : 1 - ‖(1/2 : ℝ) • (u + w)‖ ∈ modulusSet F ε := ⟨u, w, hu, hw, hε, rfl⟩
  have h := csInf_le (modulusSet_bddBelow F ε) hmem
  unfold modulus
  linarith

theorem pow_apply_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E →L[ℝ] E) (k : ℕ) (z : E) : (R ^ (k+1)) z = (R ^ k) (R z) := by
  rw [pow_succ]
  rfl

/-- Iterates of a contraction are contractions, pointwise. -/
theorem norm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1) : ∀ (k : ℕ) (z : E), ‖(R ^ k) z‖ ≤ ‖z‖
  | 0, z => by
      rw [pow_zero, ContinuousLinearMap.one_apply]
  | k+1, z => by
      rw [pow_apply_succ]
      have h1 := norm_pow_apply_le R hR k (R z)
      have h2 : ‖R z‖ ≤ ‖R‖ * ‖z‖ := R.le_opNorm z
      have h3 : ‖R‖ * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) hR
      linarith

/-- Telescoping: ‖x - R^k x‖ ≤ k ‖x - R x‖ for a contraction R. -/
theorem norm_sub_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1) (x : E) :
    ∀ k : ℕ, ‖x - (R ^ k) x‖ ≤ (k : ℝ) * ‖x - R x‖
  | 0 => by
      rw [pow_zero, ContinuousLinearMap.one_apply, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | k+1 => by
      have ih := norm_sub_pow_le R hR x k
      have hsplit : x - (R ^ (k+1)) x = (x - (R ^ k) x) + (R ^ k) (x - R x) := by
        rw [pow_apply_succ, map_sub]
        abel
      have h2 := norm_pow_apply_le R hR k (x - R x)
      rw [hsplit]
      calc ‖(x - (R ^ k) x) + (R ^ k) (x - R x)‖
          ≤ ‖x - (R ^ k) x‖ + ‖(R ^ k) (x - R x)‖ := norm_add_le _ _
        _ ≤ (k : ℝ) * ‖x - R x‖ + ‖x - R x‖ := by linarith
        _ = ((k+1 : ℕ) : ℝ) * ‖x - R x‖ := by push_cast; ring

/-- First lift inequality: ‖T x‖ ≤ ‖(U x + V T x)/2‖ when V*V = I, V*U = T, ‖V*‖ ≤ 1. -/
theorem lift_mid {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] G) (U : E →L[ℝ] F) (V : G →L[ℝ] F) (W : F →L[ℝ] G)
    (hW : ‖W‖ ≤ 1) (hWV : ∀ z, W (V z) = z) (hWU : ∀ z, W (U z) = T z) (x : E) :
    ‖T x‖ ≤ ‖(1/2 : ℝ) • (U x + V (T x))‖ := by
  have hm : W ((1/2 : ℝ) • (U x + V (T x))) = T x := by
    rw [map_smul, map_add, hWU, hWV, ← two_smul ℝ (T x), smul_smul,
      show (1/2 : ℝ) * 2 = 1 by ring, one_smul]
  calc ‖T x‖ = ‖W ((1/2 : ℝ) • (U x + V (T x)))‖ := by rw [hm]
    _ ≤ ‖W‖ * ‖(1/2 : ℝ) • (U x + V (T x))‖ := W.le_opNorm _
    _ ≤ ‖(1/2 : ℝ) • (U x + V (T x))‖ := mul_le_of_le_one_left (norm_nonneg _) hW

/-- Second lift inequality: ‖x - R x‖ ≤ ‖U x - V T x‖ when U*U = I, U*V = S, R = S T, ‖U*‖ ≤ 1. -/
theorem lift_diff {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] G) (S : G →L[ℝ] E) (R : E →L[ℝ] E)
    (U : E →L[ℝ] F) (V : G →L[ℝ] F) (Z : F →L[ℝ] E)
    (hZ : ‖Z‖ ≤ 1) (hZU : ∀ z, Z (U z) = z) (hZV : ∀ z, Z (V z) = S z)
    (hRdef : ∀ z, R z = S (T z)) (x : E) :
    ‖x - R x‖ ≤ ‖U x - V (T x)‖ := by
  have hm : Z (U x - V (T x)) = x - R x := by
    rw [map_sub, hZU, hZV, hRdef]
  calc ‖x - R x‖ = ‖Z (U x - V (T x))‖ := by rw [hm]
    _ ≤ ‖Z‖ * ‖U x - V (T x)‖ := Z.le_opNorm _
    _ ≤ ‖U x - V (T x)‖ := mul_le_of_le_one_left (norm_nonneg _) hZ

/-- Core quantitative gap: the two midpoint inequalities plus contraction iterates
    give yn ≤ 1 - δ_F((1-b)/k). -/
theorem gap_core {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : E →L[ℝ] E) (hR : ‖R‖ ≤ 1) (x : E) (hx : ‖x‖ = 1)
    (k : ℕ) (hk : 0 < k) (b : ℝ) (hb : ‖(R ^ k) x‖ ≤ b)
    (p q : F) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (yn : ℝ)
    (hmid : yn ≤ ‖(1/2 : ℝ) • (p + q)‖) (hdiff : ‖x - R x‖ ≤ ‖p - q‖) :
    yn ≤ 1 - modulus F ((1 - b) / k) := by
  have h1 : 1 - b ≤ ‖x - (R ^ k) x‖ := by
    have := norm_sub_norm_le x ((R ^ k) x)
    linarith
  have h2 := norm_sub_pow_le R hR x k
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h3 : (1 - b) / k ≤ ‖x - R x‖ := by
    rw [div_eq_mul_inv]
    have h4 : 1 - b ≤ (k : ℝ) * ‖x - R x‖ := le_trans h1 h2
    have h5 := mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr hkpos.le)
    have h6 : (k : ℝ) * ‖x - R x‖ * (k : ℝ)⁻¹ = ‖x - R x‖ := by
      rw [mul_comm (k : ℝ), mul_assoc, mul_inv_cancel₀ hkpos.ne', mul_one]
    linarith
  have h7 := midpoint_le p q hp hq (le_trans h3 hdiff)
  linarith

/-- Gap via isometric lifts: for a unit vector x, ‖T x‖ ≤ 1 - δ_F((1-b)/k),
    given the lift identities, contractive adjoints, and ‖R^k‖ ≤ b. -/
theorem gap_of_lifts {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] G) (S : G →L[ℝ] E) (R : E →L[ℝ] E)
    (U : E →L[ℝ] F) (V : G →L[ℝ] F) (W : F →L[ℝ] G) (Z : F →L[ℝ] E)
    (hT : ‖T‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1) (hZ : ‖Z‖ ≤ 1)
    (hWV : ∀ z, W (V z) = z) (hWU : ∀ z, W (U z) = T z)
    (hZU : ∀ z, Z (U z) = z) (hZV : ∀ z, Z (V z) = S z)
    (hRdef : ∀ z, R z = S (T z)) (hR : ‖R‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (b : ℝ) (hb : ‖R ^ k‖ ≤ b)
    (x : E) (hx : ‖x‖ = 1) :
    ‖T x‖ ≤ 1 - modulus F ((1 - b) / k) := by
  have hbx : ‖(R ^ k) x‖ ≤ b := by
    have := (R ^ k).le_opNorm x
    rw [hx, mul_one] at this
    linarith
  have hp : ‖U x‖ ≤ 1 := by
    have := U.le_opNorm x
    rw [hx, mul_one] at this
    linarith
  have hq : ‖V (T x)‖ ≤ 1 := by
    have h1 := V.le_opNorm (T x)
    have h2 := T.le_opNorm x
    rw [hx, mul_one] at h2
    have h3 : ‖V‖ * ‖T x‖ ≤ ‖T x‖ := mul_le_of_le_one_left (norm_nonneg _) hV
    linarith
  exact gap_core R hR x hx k hk b hbx (U x) (V (T x)) hp hq ‖T x‖
    (lift_mid T U V W hW hWV hWU x) (lift_diff T S R U V Z hZ hZU hZV hRdef x)

end MQReversal

#print axioms MQReversal.midpoint_le
#print axioms MQReversal.norm_pow_apply_le
#print axioms MQReversal.norm_sub_pow_le
#print axioms MQReversal.lift_mid
#print axioms MQReversal.lift_diff
#print axioms MQReversal.gap_core
#print axioms MQReversal.gap_of_lifts
