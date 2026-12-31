module

public import Nilsson.RankMomentUniform
public import Nilsson.RankMomentScale
import Mathlib.Tactic.Ring

/-! Sharp finite comparison for the success event under limited
rank-wise uniformity, with a quadratic exponent in the test rank. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling
open Module LinearMap Finset AllRanks Sieve
open scoped Classical
open Binary (F)

namespace Sieve

theorem cost_zero (q : ℕ) (d : ℕ) : cost q (fun _ => 0) d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [cost,ih]

theorem model_gap {m n : ℕ} (hmn : m ≤ n) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    model m n d t * 2^(d*(n-m)) ≤ t := by
  rw [model,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ ht
  have he : (ways 2 m d : ℝ) ≤ 2^(m*d) := by exact_mod_cast ways_upper 2 m d
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [← pow_add,mul_comm m d,← Nat.mul_add,Nat.add_sub_of_le hmn]

theorem distance_decay {m n : ℕ} (hmn : m ≤ n) (d : ℕ) {a t : ℝ} (ht : 0 ≤ t)
    (h : |a - full m n t| * scale 2 d ≤ model m n d t) :
    |a - full m n t| * 2^(d*(n-m) + d*(d+1)/2) ≤ 4*t := by
  have he : (2:ℝ)^(d*(d+1)/2) ≤ 4 * scale 2 d := by
    simpa only [Nat.cast_ofNat] using scale_lower 2 le_rfl d
  rw [pow_add]
  calc
    _ ≤ |a - full m n t| * (2^(d*(n-m)) * (4 * scale 2 d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (abs_nonneg _)
    _ = 4 * (|a - full m n t| * scale 2 d * 2^(d*(n-m))) := by ring
    _ ≤ 4*t := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h (by positivity)).trans (model_gap hmn d ht)) (by norm_num)

end Sieve

namespace Binary
variable {V W Ω : Type*}
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup W] [Module F W] [Finite W] [Fintype Ω]
  (b : V →ₗ[F] W) (f : Ω → (V →ₗ[F] W)) (w : Ω → ℝ)

theorem lowRank_distance (pos : ∀ a, 0 ≤ w a) {d : ℕ} (hd : 0 < d)
    (ε : ℝ) (hε : 0 ≤ ε) (h : LowRank f w d ε) :
    let m := min (finrank F V) (finrank F W)
    let n := max (finrank F V) (finrank F W)
    let t := ∑ a, w a
    |mass w (fun a => finrank F (range (b + f a)) = m) - full m n t| * scale 2 d ≤
      model m n d t + Sieve.cost 2 (fun j => ε * ways 2 m j) d := by
  let m := min (finrank F V) (finrank F W)
  let n := max (finrank F V) (finrank F W)
  have he (a : Ω) : deficit (b + f a) = 0 ↔ finrank F (range (b + f a)) = m := by
    have hr : finrank F (range (b + f a)) ≤ m :=
      le_min (b + f a).finrank_range_le (range (b + f a)).finrank_le
    change m - _ = 0 ↔ _
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hc := model_distance (fun a => deficit (b + f a)) w pos m n j
    (fun i => ε * ways 2 m i) (fun _ hi => moment_error b f w _ ε hε h hi)
  unfold head at hc
  simp_rw [he] at hc
  exact hc

end Binary

attribute [local instance] Draw.samples Draw.gv Draw.ga Draw.gw Draw.mv Draw.ma Draw.mw
  Draw.fv Draw.fa Draw.fw Draw.sourceFT Draw.targetFT Draw.targetDualFT

namespace Draw
variable {X : Type*} (C : Draw X)

def short := min (finrank F C.sourceQ) (finrank F C.targetQ)
def long := max (finrank F C.sourceQ) (finrank F C.targetQ)
def benchmark := full C.short C.long C.total

theorem optimal_distance {d : ℕ} (hd : 0 < d) (ε : ℝ) (hε : 0 ≤ ε) (h : C.lowRank d ε) :
    |C.optimal - C.benchmark| * scale 2 d ≤
      model C.short C.long d C.total + Sieve.cost 2 (fun j => ε * ways 2 C.short j) d := by
  have he (a : C.Ω) :
      finrank F (range (C.T + (C.perturb a).comp C.p)) = Defect.capacity C.p C.T ↔
      finrank F (range (induced C.p C.T (C.perturb a))) =
        min (finrank F C.sourceQ) (finrank F C.targetQ) := by
    rw [Defect.rank_formula,Defect.capacity_eq,Nat.add_right_cancel_iff]
  unfold optimal
  simp_rw [he]
  exact Binary.lowRank_distance (base C.p C.T) _ _ C.pos hd ε hε h

theorem optimal_decay {d : ℕ} (hd : 0 < d) (h : C.lowRank d 0) :
    |C.optimal - C.benchmark| * 2^(d*(C.long - C.short) + d*(d+1)/2) ≤ 4*C.total := by
  have hh := C.optimal_distance hd 0 le_rfl h
  simp only [zero_mul,cost_zero,add_zero] at hh
  exact distance_decay (show C.short ≤ C.long from min_le_max) _
    (show 0 ≤ C.total from sum_nonneg fun a _ => C.pos a) hh

end Draw
end Nilsson.Sampling
end
