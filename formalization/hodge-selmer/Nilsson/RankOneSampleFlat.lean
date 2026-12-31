module

public import Nilsson.RankOneSampleMixture
public import Nilsson.InertDraw
import Mathlib.Tactic.Linarith

/-! Equivalent pointwise sampling criterion and strictness.
Multiplication by a random element of a binary extension field
already suffices on any linearly embedded input space. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Binary
open Module LinearMap Finset
open scoped Classical

variable {V W Ω : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup W] [Module F W] [Fintype W] [Fintype (Dual F W)]
  [Fintype Ω]

omit [Fintype (Dual F W)] in
theorem sign_cancel (l : Dual F W) (h : l ≠ 0) : ∑ y, sign (l y) = 0 := by
  obtain ⟨y,hy⟩ := surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self F) h 1
  have he := Equiv.sum_comp (Equiv.addRight y) (fun x => sign (l x))
  have hs : sign 1 = -1 := ite_eq_right one_ne_zero
  simp only [Equiv.coe_addRight,map_add,sign_add,hy,hs,mul_neg_one,sum_neg_distrib] at he
  linarith

theorem point_iff (f : Ω → W) (w : Ω → ℝ) :
    (∀ l : Dual F W, l ≠ 0 → ∑ a, w a * sign (l (f a)) = 0) ↔
      ∀ y, push f w y = (∑ a, w a) / Fintype.card W := by
  constructor
  · intro h y
    have hc : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    rw [eq_div_iff hc]
    calc
      _ = ∑ a, w a * ∑ l : Dual F W, sign (l (f a)) * sign (l y) := by
        simp only [diagonal,push,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      _ = ∑ l : Dual F W, (∑ a, w a * sign (l (f a))) * sign (l y) := by
        simp only [mul_sum,sum_mul,mul_assoc]
        rw [sum_comm]
      _ = _ := by
        rw [sum_eq_single 0]
        · simp
        · intro l _ hl
          rw [h l hl,zero_mul]
        · simp
  intro h l hl
  rw [← push_sum f w (fun x => sign (l x))]
  simp_rw [h]
  rw [← mul_sum,sign_cancel l hl,mul_zero]

omit [Fintype V] in
theorem rankOne_iff (f : Ω → V →ₗ[F] W) (w : Ω → ℝ) :
    (∀ x : V, x ≠ 0 → ∀ l : Dual F W, l ≠ 0 →
      ∑ a, w a * sign (l (f a x)) = 0) ↔
    ∀ x : V, x ≠ 0 → ∀ y, push (fun a => f a x) w y = (∑ a, w a) / Fintype.card W :=
  forall_congr' fun _ => forall_congr' fun _ => point_iff _ _

omit [Fintype V] [Fintype W] [Fintype (Dual F W)] in
theorem full_implies_rankOne [Fintype (V →ₗ[F] W)]
    (f : Ω → V →ₗ[F] W) (w : Ω → ℝ) (c : ℝ)
    (flat : push f w = fun _ => c) (x : V) (hx : x ≠ 0)
    (l : Dual F W) (hl : l ≠ 0) : ∑ a, w a * sign (l (f a x)) = 0 := by
  let e : Dual F (V →ₗ[F] W) := l.comp (LinearMap.applyₗ (R := F) (M := V) (M₂ := W) x)
  obtain ⟨y,hy⟩ := surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self F) hl 1
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one F hx
  have he : e ≠ 0 := by
    intro hz
    have h : e (d.smulRight y) = 1 := by
      change l (d x • y) = _
      rw [hd,one_smul,hy]
    rw [hz,LinearMap.zero_apply] at h
    exact zero_ne_one h
  change ∑ a, w a * sign (e (f a)) = 0
  rw [← push_sum f w (fun u => sign (e u)),flat,← mul_sum,sign_cancel e he,mul_zero]

section Example
variable {K : Type*} [Field K] [Algebra F K] [Fintype K]

def multiply (i : V →ₗ[F] K) (a : K) : V →ₗ[F] K := a • i

omit [Fintype V] in
theorem multiply_rankOne (i : V →ₗ[F] K) (hi : Function.Injective i)
    (x : V) (hx : x ≠ 0) (l : Dual F K) (hl : l ≠ 0) :
    ∑ a, sign (l (multiply i a x)) = 0 := by
  have hn : i x ≠ 0 := (map_ne_zero_iff i hi).mpr hx
  exact (Equiv.sum_comp (Equiv.mulRight₀ _ hn) (fun a => sign (l a))).trans (sign_cancel l hl)

/-- The sample has only |K| atoms among |K|^dim V possible maps.
At least one map has zero weight while all rank-one tests vanish. -/
theorem multiply_strict (i : V →ₗ[F] K) (hi : Function.Injective i)
    (hd : 1 < finrank F V) :
    (∀ x : V, x ≠ 0 → ∀ l : Dual F K, l ≠ 0 →
      ∑ a, (1:ℝ) * sign (l (multiply i a x)) = 0) ∧
    ∃ g, push (multiply i) (fun _ => 1) g = 0 ∧
      push (multiply i) (fun _ => 1) (multiply i 0) ≥ 1 := by
  constructor
  · intro x hx l hl
    simp only [one_mul,multiply_rankOne i hi x hx l hl]
  have hs : ¬ Function.Surjective (multiply i) := by
    intro h
    have hh := Nat.card_le_card_of_surjective _ h
    rw [uniform_map_count F V K,Module.natCard_eq_pow_finrank (K := F) (V := K)] at hh
    have hp : 0 < finrank F K := Module.finrank_pos
    exact (Nat.pow_lt_pow_right (show 1 < Nat.card F from Finite.one_lt_card)
      (show finrank F K < finrank F V * finrank F K by nlinarith)).not_ge hh
  obtain ⟨g,hg⟩ := not_forall.mp hs
  refine ⟨g,sum_eq_zero (fun a _ => ite_eq_right (fun h => hg ⟨a,h⟩)),?_⟩
  let f (a : K) : ℝ := if multiply i a = multiply i 0 then 1 else 0
  have h : f 0 = 1 := ite_eq_left rfl
  exact h.ge.trans (single_le_sum (f := f) (fun a _ => by unfold f; split <;> norm_num) (mem_univ _))

end Example
end Nilsson.Sampling.Binary
end
