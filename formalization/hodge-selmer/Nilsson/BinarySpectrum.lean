module

public import Nilsson.Sampling
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A finite Parseval bound for rank-failure events under an arbitrary
joint law. The cyclic group here has order two throughout. -/
@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Binary
open Module Finset
open scoped Classical
abbrev F := ZMod 2

def sign (x : F) : ℝ := if x = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := ite_eq_left rfl

theorem sign_add (x y : F) : sign (x+y) = sign x * sign y := by
  have cases' : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases cases' x with rfl|rfl <;> rcases cases' y with rfl|rfl <;>
    simp [sign,show (1:F)+1 = 0 by decide]

variable {B : Type*} [AddCommGroup B] [Module F B] [Fintype B] [Fintype (Dual F B)]

theorem card_dual : Fintype.card (Dual F B) = Fintype.card B := by
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := F) (V := Dual F B),
    Module.natCard_eq_pow_finrank (K := F) (V := B),Subspace.dual_finrank_eq]

theorem orthogonal (x : B) :
    ∑ l : Dual F B, sign (l x) = if x = 0 then (Fintype.card B : ℝ) else 0 := by
  by_cases e : x = 0
  · simp [e,card_dual]
  rw [ite_eq_right e]
  have h : ¬ ∀ l : Dual F B, l x = 0 := mt (Module.forall_dual_apply_eq_zero_iff F x).mp e
  obtain ⟨d,hd⟩ := not_forall.mp h
  have he : (∑ l : Dual F B, sign (l x)) = ∑ l : Dual F B, sign ((l+d) x) :=
    (Equiv.sum_comp (Equiv.addRight d) (fun l : Dual F B => sign (l x))).symm
  have hs : sign (d x) = -1 := ite_eq_right hd
  simp only [LinearMap.add_apply,sign_add,hs,mul_neg_one,sum_neg_distrib] at he
  linarith

theorem diagonal (x y : B) :
    ∑ l : Dual F B, sign (l x) * sign (l y) =
      if x = y then (Fintype.card B : ℝ) else 0 := by
  have neg : -y = y := by
    have e : y + y = 0 := by
      simpa only [add_smul,one_smul,zero_smul] using
        congrArg (fun a : F => a • y) (show (1:F)+1 = 0 by decide)
    exact (neg_eq_iff_add_eq_zero.mpr e)
  simpa only [sub_eq_add_neg,neg,map_add,sign_add,
    show x+y = 0 ↔ x = y by rw [← neg,← sub_eq_add_neg,sub_eq_zero,neg]]
    using orthogonal (x-y)

def bias (w : B → ℝ) (l : Dual F B) : ℝ := ∑ x, w x * sign (l x)

theorem parseval (w : B → ℝ) :
    (∑ l : Dual F B, (bias w l)^2) = Fintype.card B * ∑ x, (w x)^2 := by
  unfold bias
  simp only [sq,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ y : B, w x * w y * ∑ l : Dual F B, sign (l x) * sign (l y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    _ = _ := by simp [diagonal, mul_ite, mul_comm]

def energy (w : B → ℝ) := ∑ l : Dual F B, if l = 0 then 0 else (bias w l)^2

def center (w : B → ℝ) (x : B) := w x - (∑ y, w y) / Fintype.card B

theorem energy_formula (w : B → ℝ) :
    energy w = Fintype.card B * ∑ x, (center w x)^2 := by
  have h0 : bias w 0 = ∑ x, w x := by simp [bias]
  have hs : energy w + (∑ x, w x)^2 = Fintype.card B * ∑ x, (w x)^2 := by
    rw [← parseval,← h0]
    unfold energy
    have hsingle : (bias w 0)^2 =
        ∑ l : Dual F B, if l = 0 then (bias w l)^2 else 0 := by simp
    rw [hsingle]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    split <;> simp
  rw [eq_sub_of_add_eq hs]
  simp only [center,sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    sum_const,card_univ,nsmul_eq_mul]
  have h : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

end Nilsson.Sampling.Binary
