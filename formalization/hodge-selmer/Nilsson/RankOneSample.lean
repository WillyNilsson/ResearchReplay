module

public import Nilsson.Draws
public import Nilsson.AllRanksExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Walsh tests of rank one. The same signed sum controls both sides
of the dimension inequality, including rectangular maps. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Binary
open Module LinearMap Finset
open scoped Classical

variable {V W Ω : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup W] [Module F W] [Fintype W] [Fintype (Dual F W)]
  [Fintype Ω]

theorem card_real (V : Type*) [AddCommGroup V] [Module F V] [Fintype V] :
    (Fintype.card V : ℝ) = 2 ^ finrank F V := by
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
    show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card]]
  push_cast
  rfl

def traceOne (g : V →ₗ[F] W) : ℝ :=
  ∑ x ∈ univ.erase (0:V), ∑ l ∈ univ.erase (0:Dual F W), sign (l (g x))

theorem traceOne_eq (g : V →ₗ[F] W) :
    traceOne g =
      (2:ℝ)^(max (finrank F V) (finrank F W)) *
        (2^(min (finrank F V) (finrank F W) - finrank F (range g)) - 1) -
      (2^min (finrank F V) (finrank F W) - 1) := by
  let := Fintype.ofFinite (ker g)
  have he : (∑ x : V, ∑ l : Dual F W, sign (l (g x))) =
      (2:ℝ)^finrank F (ker g) * 2^finrank F W := by
    simp_rw [orthogonal]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hc : #{x : V | g x = 0} = Fintype.card (ker g) := by
      rw [Fintype.card_subtype]
      simp only [mem_ker]
    rw [hc,card_real,card_real]
  have hr : finrank F (ker g) + finrank F W = max (finrank F V) (finrank F W) +
      (min (finrank F V) (finrank F W) - finrank F (range g)) := by
    have := g.finrank_range_add_finrank_ker
    have := (range g).finrank_le
    omega
  rw [← pow_add,hr,pow_add] at he
  have hp : (2:ℝ)^finrank F V + 2^finrank F W =
      2^min (finrank F V) (finrank F W) + 2^max (finrank F V) (finrank F W) := by
    rcases le_total (finrank F V) (finrank F W) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  unfold traceOne
  rw [sum_erase_eq_sub (mem_univ _)]
  simp_rw [sum_erase_eq_sub (mem_univ _),LinearMap.zero_apply,sign_zero]
  rw [sum_sub_distrib,he,sum_const,card_univ,nsmul_eq_mul,card_real]
  simp only [map_zero,sign_zero,sum_const,card_univ,nsmul_eq_mul,card_dual,card_real]
  linarith

variable (b : V →ₗ[F] W) (f : Ω → (V →ₗ[F] W)) (w : Ω → ℝ)

def rankOneSum : ℝ :=
  ∑ x ∈ univ.erase (0:V), ∑ l ∈ univ.erase (0:Dual F W),
    sign (l (b x)) * ∑ a, w a * sign (l (f a x))

omit [Fintype W] in
theorem rankOneSum_eq :
    rankOneSum b f w = ∑ a, w a * traceOne (b + f a) := by
  unfold rankOneSum traceOne
  simp only [mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun l _ => sum_congr rfl fun a _ => ?_
  rw [LinearMap.add_apply,map_add,sign_add]
  ring

omit [Fintype W] in
theorem rankOneSum_zero (flat : ∀ x : V, x ≠ 0 → ∀ l : Dual F W, l ≠ 0 →
    ∑ a, w a * sign (l (f a x)) = 0) : rankOneSum b f w = 0 := by
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro l hl
  rw [flat x (mem_erase.mp hx).1 l (mem_erase.mp hl).1,mul_zero]

/-- A signed estimate for every threshold, based only on rank-one tests.
For d = 1 the factor (2^d - 1) is one. -/
theorem rankOne_tail (pos : ∀ a, 0 ≤ w a) (d : ℕ) :
    let m := finrank F V
    let n := finrank F W
    mass w (fun a => finrank F (range (b + f a)) + d ≤ min m n) *
        (2^d - 1) * 2^max m n ≤
      (∑ a, w a) * (2^min m n - 1) + rankOneSum b f w := by
  dsimp only
  unfold mass
  rw [rankOneSum_eq,sum_mul,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [traceOne_eq]
  let r := finrank F (range (b + f a))
  let m := min (finrank F V) (finrank F W)
  let n := max (finrank F V) (finrank F W)
  calc
    _ ≤ w a * ((2:ℝ)^(m-r) - 1) * 2^n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      split
      next h =>
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_right₀
          (by norm_num : (1:ℝ) ≤ 2) (show d ≤ m-r by unfold m r; omega)) _) (pos a)
      rw [zero_mul]
      exact mul_nonneg (pos a) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    _ = _ := by unfold r m n; ring

theorem rankOne_gap (pos : ∀ a, 0 ≤ w a) (d : ℕ)
    (hd : d ≤ Nat.dist (finrank F V) (finrank F W)) :
    let m := finrank F V
    let n := finrank F W
    mass w (fun a => finrank F (range (b + f a)) < min m n) ≤
      (1/2:ℝ)^d * (∑ a, w a) + rankOneSum b f w / 2^max m n := by
  dsimp only
  have hm := rankOne_tail b f w pos 1
  dsimp only at hm
  simp only [← Nat.lt_iff_add_one_le,pow_one,show (2:ℝ)-1 = 1 by norm_num,mul_one] at hm
  rw [div_pow,one_pow]
  let m := min (finrank F V) (finrank F W)
  let n := max (finrank F V) (finrank F W)
  have he : (2:ℝ)^m - 1 ≤ 1 / 2^d * 2^n := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans ?_
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    rw [Nat.dist_eq_max_sub_min] at hd
    unfold m n
    omega
  have ht := mul_le_mul_of_nonneg_left he (sum_nonneg (s := univ) (fun a _ => pos a))
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity),sub_mul,sub_le_iff_le_add']
  unfold m n at ht
  exact hm.trans (add_le_add_left (by simpa only [mul_assoc,mul_left_comm,mul_comm] using ht) _)

end Nilsson.Sampling.Binary
end
