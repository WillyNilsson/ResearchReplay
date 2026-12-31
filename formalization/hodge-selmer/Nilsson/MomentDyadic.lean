module

public import Nilsson.MomentLattice
public import Nilsson.MomentModulus
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summing deep-cusp boxes at dyadic parameters

The fixed-box theorem gives the same bound on every shell. Summing
the two geometric ratios saves the reciprocal of the cusp threshold.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset

def decay (i : ℕ) := (1/2 : ℝ)^i

theorem decay_nonneg (i : ℕ) : 0 ≤ decay i := by unfold decay; positivity

theorem decay_sum (I : Finset ℕ) : (∑ i ∈ I, decay i) ≤ 2 := by
  have hn : (0 : ℝ) ≤ 1/2 := by norm_num
  have ht : (1/2 : ℝ) < 1 := by norm_num
  have h := (summable_geometric_of_lt_one hn ht).sum_le_tsum I
    (fun _ _ => pow_nonneg hn _)
  rw [tsum_geometric_of_lt_one hn ht] at h
  norm_num at h
  simpa [decay] using h

theorem decay_bound {M : ℝ} (hM : 0 ≤ M) (I : Finset ℕ) {f : ℕ → ℝ}
    (h : ∀ i ∈ I, f i ≤ decay i * M) : (∑ i ∈ I, f i) ≤ 2 * M := by
  refine (sum_le_sum h).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (decay_sum I) hM

/-- Finite dyadic upper sums. Each shell permits an arbitrary choice of
box, including boxes enlarged by an absolute factor in H. -/
structure Shells (H D : ℝ) (q : ℕ) where
  outer : Finset ℕ
  inner : ℕ → Finset ℕ
  points : ℕ → ℕ → Finset Mat
  box : ∀ i ∈ outer, ∀ j ∈ inner i, ∃ u v : ℝ,
    D*2^i ≤ u ∧ 2^j ≤ v ∧ v ≤ u ∧ ∀ B ∈ points i j, Member H u v q B

def Shells.mass {H D : ℝ} {q : ℕ} (T : Shells H D q) :=
  (∑ i ∈ T.outer, decay i *
    ∑ j ∈ T.inner i, decay j * (T.points i j).card) / D

theorem cuspConstant_pos {ε : ℝ} (hε : 0 < ε) : 0 < cuspConstant ε := by
  have h := divisorConstant_pos (by positivity : 0 < ε/3)
  unfold cuspConstant
  positivity

theorem Shells.bound {H D ε : ℝ} {q : ℕ} (T : Shells H D q)
    (hε : 0 < ε) (hq : Squarefree q) (hH : (q : ℝ) ≤ H) (hD : 0 < D) (hd : H < q*D) :
    T.mass ≤ 4 * (cuspConstant ε * H^(10+ε) / (q : ℝ)^6) / D := by
  let M := cuspConstant ε * H^(10+ε) / (q : ℝ)^6
  have hh := (Nat.cast_nonneg q).trans hH
  have hc := cuspConstant_pos hε
  have hm : 0 ≤ M := by unfold M; positivity
  unfold mass
  apply div_le_div_of_nonneg_right _ hD.le
  change _ ≤ 4 * M
  rw [show 4*M = 2*(2*M) by ring]
  refine decay_bound (by positivity) _ ?_
  intro i hi
  refine mul_le_mul_of_nonneg_left (decay_bound hm _ ?_) (decay_nonneg i)
  intro j hj
  obtain ⟨u,v,hu,hv,ho,hP⟩ := T.box i hi j hj
  have h₁ : 1 ≤ v := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  have h₂ : D ≤ u := (le_mul_of_one_le_right hD.le (one_le_pow₀ (by norm_num))).trans hu
  have he : H < q*u := hd.trans_le (mul_le_mul_of_nonneg_left h₂ (by positivity))
  exact mul_le_mul_of_nonneg_left (cusp_count hε ⟨hq,hH,ho,h₁,he⟩ _ hP) (decay_nonneg j)


theorem q_le {n : ℕ} (hn : 0 < n) : q n ≤ n := by
  obtain ⟨k,_,he⟩ := small_factor hn
  have hd : q n ∣ s n := ⟨k,he.symm⟩
  exact Nat.le_of_dvd hn (hd.trans (show s n ∣ n from ⟨r n,by rw [mul_comm,decompose hn.ne']⟩))

/-- The lower bound on q ensures H < qu throughout the high-u range. -/
theorem Regular.deep {X C η t : ℝ} {n : ℕ} (r : Regular X η t n)
    (hx : 1 ≤ X) (hη : 0 < η) (hC : 6*C < X^η) :
    C*X < q n * X^(1000*η) := by
  have hX : 0 < X := zero_lt_one.trans_le hx
  have h₁ : X^η ≤ X^(998*η) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have he : X^(998*η) * X = X^(1-2*η) * X^(1000*η) := by
    conv_lhs => rhs; rw [← Real.rpow_one X]
    rw [← Real.rpow_add hX,← Real.rpow_add hX]
    congr 1
    ring
  have hl := mul_lt_mul_of_pos_right (hC.trans_le h₁) hX
  rw [he] at hl
  have hu := mul_le_mul_of_nonneg_right r.modulus
    (by positivity : 0 ≤ X^(1000*η))
  linarith only [hl,hu]

/-- Divide X^a by q^6, paying the loss X^(12η) from the lower bound on q. -/
theorem Regular.exponent {X η t a : ℝ} {n : ℕ} (r : Regular X η t n)
    (hx : 1 ≤ X) (ha : a ≤ 10-13*η) :
    X^a / (q n : ℝ)^6 ≤ 6^6 * X^(4-η) := by
  have hX : 0 < X := zero_lt_one.trans_le hx
  have hq : 0 < (q n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero r.squarefree.ne_zero
  rw [div_le_iff₀ (by positivity)]
  have he : X^a ≤ (X^(1-2*η))^6 * X^(4-η) := by
    rw [← Real.rpow_mul_natCast hX.le, ← Real.rpow_add hX]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith
  refine he.trans ?_
  have h := pow_le_pow_left₀ (by positivity) r.modulus 6
  rw [mul_pow] at h
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ X^(4-η))]

/-- The expression in the compact geometric sieve with δ = 10⁶ η and
δ' = 1000 η. -/
def compactTerm (X η : ℝ) (q : ℕ) :=
  X^(-(1000000*η)/2) * (X^(1 + 2*(1000*η)))^10 / (q : ℝ)^6

theorem Regular.compact {X η t : ℝ} {n : ℕ} (r : Regular X η t n)
    (hx : 1 ≤ X) (hη : 0 < η) :
    compactTerm X η (q n) ≤ 6^6 * X^(4-η) := by
  have hX : 0 < X := zero_lt_one.trans_le hx
  rw [compactTerm, ← Real.rpow_mul_natCast hX.le, ← Real.rpow_add hX]
  exact r.exponent hx (by push_cast; linarith)

/-- Regular cusp count after summing the dyadic box majorant. -/
theorem Regular.shells {X C η t : ℝ} {n : ℕ} (r : Regular X η t n)
    (hx : 1 ≤ X) (hc : 1 ≤ C) (hη : 0 < η) (hC : 6*C < X^η)
    (hn : 0 < n) (hu : (n : ℝ) ≤ C*X)
    (T : Shells (C*X) (X^(1000*η)) (q n)) :
    T.mass ≤ 4 * cuspConstant η * C^(10+η) * (6^6 * X^(4-η)) := by
  have hX : 0 < X := zero_lt_one.trans_le hx
  have hpos : 0 < C := zero_lt_one.trans_le hc
  have hq : (q n : ℝ) ≤ C*X := (Nat.cast_le.mpr (q_le hn)).trans hu
  refine (T.bound hη r.squarefree hq (by positivity) (r.deep hx hη hC)).trans ?_
  have hc' := cuspConstant_pos hη
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (r.exponent (a := 10+η-1000*η) hx (by linarith)) (by positivity))
  rw [Real.mul_rpow hpos.le hX.le, Real.rpow_sub hX]
  ring

end Nilsson.Moment
end
