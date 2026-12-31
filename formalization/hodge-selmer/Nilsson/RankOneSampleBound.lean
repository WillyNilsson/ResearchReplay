module

public import Nilsson.RankOneSampleTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic deficiency tails for weighted draws with low-rank bias. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Binary
open Module LinearMap Finset AllRanks Frames
open scoped Classical

variable {V W Ω : Type*}
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup W] [Module F W] [Finite W] [Fintype Ω]

theorem point_upper {B : Type*} [AddCommGroup B] [Module F B]
    [Fintype B] [Fintype (Dual F B)] (f : Ω → B) (w : Ω → ℝ) (ε : ℝ)
    (h : ∀ l : Dual F B, l ≠ 0 → |∑ a, w a * sign (l (f a))| ≤ ε) (y : B) :
    mass w (fun a => f a = y) * Fintype.card B ≤
      (∑ a, w a) + (Fintype.card B - 1) * ε := by
  let c (l : Dual F B) := (∑ a, w a * sign (l (f a))) * sign (l y)
  have he : mass w (fun a => f a = y) * Fintype.card B = ∑ l, c l := by
    calc
      _ = ∑ a, w a * ∑ l : Dual F B, sign (l (f a)) * sign (l y) := by
        simp only [diagonal,mass,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      _ = _ := by
        simp only [c,mul_sum,sum_mul,mul_assoc]
        rw [sum_comm]
  have h0 : c 0 = ∑ a, w a := by simp [c]
  rw [he,← add_sum_erase _ c (mem_univ 0),h0]
  have hu : ∑ l ∈ univ.erase (0:Dual F B), c l ≤ ∑ _l ∈ univ.erase (0:Dual F B), ε := by
    refine sum_le_sum fun l hl => ?_
    have hb := abs_le.mp (h l (mem_erase.mp hl).1)
    unfold c
    by_cases hz : l y = 0
    · rw [hz,sign_zero,mul_one]
      exact hb.2
    rw [show sign (l y) = -1 from ite_eq_right hz,mul_neg_one]
    exact neg_le.mpr hb.1
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,card_dual,
    Nat.cast_sub Fintype.card_pos,Nat.cast_one] at hu
  exact add_le_add_right hu _

variable (b : V →ₗ[F] W) (f : Ω → (V →ₗ[F] W)) (w : Ω → ℝ) (d : ℕ) (ε : ℝ)

omit [Finite V] in
theorem frame_upper (h : LowRank f w d ε) (i : Frame F V d) :
    mass w (fun a => (b + f a).comp i.val = 0) * (2:ℝ)^(d * finrank F W) ≤
      (∑ a, w a) + (2^(d * finrank F W) - 1) * ε := by
  let B := (Fin d → F) →ₗ[F] W
  let := finite_maps F (Fin d → F) W
  let := Fintype.ofFinite B
  let := finite_maps F B F
  let := Fintype.ofFinite (Dual F B)
  have he (a : Ω) : (b + f a).comp i.val = 0 ↔ (f a).comp i.val = -(b.comp i.val) := by
    rw [add_comp,add_comm,eq_neg_iff_add_eq_zero]
  have hc : (Fintype.card B : ℝ) = 2^(d * finrank F W) := by
    rw [← Nat.card_eq_fintype_card,uniform_map_count,finrank_pi,Fintype.card_fin,
      show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card]]
    push_cast
    rfl
  simp_rw [he,← hc]
  exact point_upper (fun a => (f a).comp i.val) w ε (lowRank_frame f w d ε h i) _

theorem lowRank_bound (pos : ∀ a, 0 ≤ w a) (h : LowRank f w d ε) :
    let m := min (finrank F V) (finrank F W)
    let n := max (finrank F V) (finrank F W)
    mass w (fun a => finrank F (range (b + f a)) + d ≤ m) * ways 2 d d *
      (2:ℝ)^(d*n) ≤ ((∑ a, w a) + (2^(d*n) - 1) * ε) * ways 2 m d := by
  dsimp only
  have hc : Nat.card F = 2 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have H := weighted_bound (fun a => b + f a) w pos d
    ((∑ a, w a) + (2^(d*max (finrank F V) (finrank F W)) - 1) * ε)
  rw [hc] at H
  push_cast at H
  apply H
  · intro hm i
    rw [max_eq_right hm]
    exact frame_upper b f w d ε h i
  intro hm i
  let := finite_maps F V F
  have hd := frame_upper b.dualMap _ _ _ _ (lowRank_dual f w d ε h) i
  rw [Subspace.dual_finrank_eq] at hd
  rw [max_eq_left hm.le]
  simpa only [LinearMap.dualMap_def,map_add] using hd

theorem simplify_weight {a B : ℝ} {m n d : ℕ} (hmn : m ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ B)
    (h : a * ways 2 d d * 2^(d*n) ≤ B * ways 2 m d) :
    a * 2^(d*((n-m)+d)) ≤ 4*B := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(m*d) by positivity)
  have he : d*((n-m)+d) + m*d = d*d + d*n := by
    calc
      _ = d*d + d*((n-m)+m) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hmn]
  have hl : (2:ℝ)^(d*d) ≤ 4*ways 2 d d := by exact_mod_cast ways_lower (le_refl 2) d
  have hu : (ways 2 m d : ℝ) ≤ 2^(m*d) := by exact_mod_cast ways_upper 2 m d
  calc
    _ = a * 2^(d*d) * 2^(d*n) := by rw [mul_assoc, ← pow_add, he, pow_add, mul_assoc]
    _ ≤ a * (4*ways 2 d d) * 2^(d*n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl ha) (by positivity)
    _ = 4 * (a * ways 2 d d * 2^(d*n)) := by ring
    _ ≤ 4 * (B * ways 2 m d) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 4 * B * 2^(m*d) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hb) (by norm_num)

theorem lowRank_tail (pos : ∀ a, 0 ≤ w a) (hε : 0 ≤ ε) (h : LowRank f w d ε) :
    let m := min (finrank F V) (finrank F W)
    let n := max (finrank F V) (finrank F W)
    mass w (fun a => finrank F (range (b + f a)) + d ≤ m) *
      2^(d*(Nat.dist (finrank F V) (finrank F W) + d)) ≤
      4 * ((∑ a, w a) + (2^(d*n) - 1) * ε) := by
  dsimp only
  rw [Nat.dist_eq_max_sub_min]
  refine simplify_weight min_le_max ?_ ?_ (lowRank_bound b f w d ε pos h)
  · exact sum_nonneg fun a _ => by split <;> first | exact pos a | exact le_rfl
  · exact add_nonneg (sum_nonneg fun a _ => pos a)
      (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hε)

end Nilsson.Sampling.Binary
end
