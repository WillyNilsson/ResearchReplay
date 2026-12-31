module

public import Nilsson.RankMomentCompare
public import Nilsson.RankMomentRow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Comparison with the exact full-rank mass, valid at every
positive level of the rank sieve, including impossible deficiencies. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Sieve
open Module LinearMap Finset AllRanks Frames
open scoped Classical
open Binary (F)

def full (m n : ℕ) (t : ℝ) : ℝ := t / 2^(m*n) * ways 2 n m

section Uniform
variable (m n : ℕ)
abbrev Rect := (Fin m → F) →ₗ[F] (Fin n → F)

local instance rectFT : Fintype (Rect m n) := by
  let := finite_maps F (Fin m → F) (Fin n → F)
  exact Fintype.ofFinite _

theorem rect_card : Fintype.card (Rect m n) = 2^(m*n) := by
  rw [← Nat.card_eq_fintype_card,uniform_map_count,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin,show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card]]

def uniform (t : ℝ) (_ : Rect m n) := t / 2^(m*n)
def nullity (f : Rect m n) := finrank F (ker f)

theorem uniform_total (t : ℝ) : (∑ f : Rect m n, uniform m n t f) = t := by
  unfold uniform
  rw [sum_const,card_univ,nsmul_eq_mul,rect_card]
  push_cast
  field_simp

theorem uniform_moment (t : ℝ) (d : ℕ) :
    moment 2 (nullity m n) (uniform m n t) d = model m n d t := by
  have H := frame_moment F (Fin m → F) (Fin n → F) d
  rw [finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin,
    show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card],
    Nat.card_eq_fintype_card,rect_card] at H
  have he : (∑ f : Rect m n, (ways 2 (nullity m n f) d : ℝ)) * 2^(d*n) =
      (2:ℝ)^(m*n) * ways 2 m d := by exact_mod_cast H
  unfold moment uniform model
  rw [← mul_sum]
  field_simp
  linarith [congrArg (fun y : ℝ => y*t) he]

theorem uniform_head (t : ℝ) : head (nullity m n) (uniform m n t) = full m n t := by
  have he (f : Rect m n) : nullity m n f = 0 ↔ Function.Injective f := by
    rw [nullity,Submodule.finrank_eq_zero,ker_eq_bot]
  have hc : Nat.card {f : Rect m n // Function.Injective f} = ways 2 n m := by
    rw [injections_count,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin,
      show Nat.card F = 2 by rw [Nat.card_eq_fintype_card,ZMod.card]]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hc
  unfold head mass uniform full
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,hc,mul_comm]

end Uniform

attribute [local instance] rectFT

variable {Ω : Type*} [Fintype Ω]

theorem model_distance (z : Ω → ℕ) (w : Ω → ℝ) (pos : ∀ a, 0 ≤ w a)
    (m n d : ℕ) (r : ℕ → ℝ)
    (h : ∀ j ≤ d+1, |moment 2 z w j - model m n j (∑ a, w a)| ≤ r j) :
    |head z w - full m n (∑ a, w a)| * scale 2 (d+1) ≤
      model m n (d+1) (∑ a, w a) + cost 2 r (d+1) := by
  let t := ∑ a, w a
  have ht : 0 ≤ t := sum_nonneg fun a _ => pos a
  have hu (f : Rect m n) : 0 ≤ uniform m n t f := by unfold uniform; positivity
  have hh := compare 2 z w (nullity m n) (uniform m n t) r le_rfl pos hu
    (uniform_total m n t).symm d (fun j hj => by rw [uniform_moment]; exact h j hj)
  rwa [uniform_head,uniform_moment] at hh

end Nilsson.Sampling.Sieve
end
