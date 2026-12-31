module

public import Nilsson.RankMomentFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Walsh estimates give all deficiency frame moments up through
the allowed tensor rank, with explicit errors. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Binary
open Module LinearMap Finset AllRanks Frames
open scoped Classical

variable {V W Ω : Type*}
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup W] [Module F W] [Finite W] [Fintype Ω]

theorem point_error {B : Type*} [AddCommGroup B] [Module F B]
    [Fintype B] [Fintype (Dual F B)] (f : Ω → B) (w : Ω → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ l : Dual F B, l ≠ 0 → |∑ a, w a * sign (l (f a))| ≤ ε) (y : B) :
    |mass w (fun a => f a = y) - (∑ a, w a) / Fintype.card B| ≤ ε := by
  have hn : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hu := point_upper f w ε h y
  have hl := point_upper f (fun a => -w a) ε
    (fun l hl => by simp only [neg_mul,sum_neg_distrib,abs_neg]; exact h l hl) y
  have he : mass (fun a => -w a) (fun a => f a = y) = -mass w (fun a => f a = y) := by
    unfold mass
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    split <;> simp
  rw [he,sum_neg_distrib] at hl
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ hn]
    linarith
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hn]
  linarith

variable (b : V →ₗ[F] W) (f : Ω → (V →ₗ[F] W)) (w : Ω → ℝ) (d : ℕ) (ε : ℝ)

omit [Finite V] [Finite W] in
theorem lowRank_step (h : LowRank f w (d+1) ε) : LowRank f w d ε := by
  intro x l hn
  let y : Fin (d+1) → V := Fin.snoc x 0
  let p : Fin (d+1) → Dual F W := Fin.snoc l 0
  have he (g : V →ₗ[F] W) : tensorValue y p g = tensorValue x l g := by
    unfold tensorValue
    rw [Fin.sum_univ_castSucc]
    simp only [y,p,Fin.snoc_last,Fin.snoc_castSucc,LinearMap.zero_apply,add_zero]
  simp_rw [← he]
  exact h y p (by simp_rw [he]; exact hn)

omit [Finite V] [Finite W] in
theorem lowRank_mono (h : LowRank f w d ε) {j : ℕ} (hj : j ≤ d) : LowRank f w j ε := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih (lowRank_step f w _ ε h)

omit [Finite V] in
theorem frame_error (hε : 0 ≤ ε) (h : LowRank f w d ε) (i : Frame F V d) :
    |mass w (fun a => (b + f a).comp i.val = 0) -
      (∑ a, w a) / (Nat.card F:ℝ)^(d * finrank F W)| ≤ ε := by
  let B := (Fin d → F) →ₗ[F] W
  let := finite_maps F (Fin d → F) W
  let := Fintype.ofFinite B
  let := finite_maps F B F
  let := Fintype.ofFinite (Dual F B)
  have he (a : Ω) : (b + f a).comp i.val = 0 ↔ (f a).comp i.val = -(b.comp i.val) := by
    rw [add_comp,add_comm,eq_neg_iff_add_eq_zero]
  have hc : (Fintype.card B : ℝ) = (Nat.card F:ℝ)^(d * finrank F W) := by
    rw [← Nat.card_eq_fintype_card,uniform_map_count,finrank_pi,Fintype.card_fin,Nat.cast_pow]
  simp_rw [he,← hc]
  exact point_error (fun a => (f a).comp i.val) w ε hε (lowRank_frame f w d ε h i) _

def deficit (g : V →ₗ[F] W) :=
  min (finrank F V) (finrank F W) - finrank F (range g)

theorem moment_error (hε : 0 ≤ ε) (h : LowRank f w d ε) {j : ℕ} (hj : j ≤ d) :
    let m := min (finrank F V) (finrank F W)
    let n := max (finrank F V) (finrank F W)
    |moment 2 (fun a => deficit (b + f a)) w j - (∑ a, w a) / 2^(j*n) * ways 2 m j| ≤
      ε * ways 2 m j := by
  have hc : Nat.card F = 2 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have hh := lowRank_mono f w d ε h hj
  dsimp only [deficit]
  rcases le_total (finrank F V) (finrank F W) with he|he
  · rw [min_eq_left he,max_eq_right he]
    have hm := weighted_moment _ _ j ε (frame_error b f w j ε hε hh)
    rw [hc] at hm
    push_cast at hm
    exact hm
  let := finite_maps F W F
  let := finite_maps F V F
  have hm := weighted_moment _ _ j ε (frame_error b.dualMap _ _ j ε hε (lowRank_dual f w j ε hh))
  rw [hc,Subspace.dual_finrank_eq,Subspace.dual_finrank_eq] at hm
  push_cast at hm
  rw [min_eq_right he,max_eq_left he]
  have hr (a : Ω) : finrank F (range (b.dualMap + (f a).dualMap)) =
      finrank F (range (b + f a)) := by
    rw [← finrank_range_dualMap_eq_finrank_range (b + f a)]
    have he' : (b + f a).dualMap = b.dualMap + (f a).dualMap := map_add Module.Dual.transpose b (f a)
    rw [he']
  simpa only [hr] using hm

end Nilsson.Sampling.Binary
end
