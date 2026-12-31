module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

/-! A support-preserving idempotent lift in an arbitrary associative ring.
The same iterations also respect an adjoint operation. -/
@[expose] public section
namespace Nilsson.Projector

variable {R S : Type*} [Ring R] [Ring S]

/-- Every term has positive degree, so the final arrow can be kept fixed. -/
def step (x : R) : R := x*x*(3-2*x)

def correct (x : R) : ℕ → R
  | 0 => x
  | n+1 => correct (step x) n

theorem step_error (x : R) :
    step x * step x - step x = ((2*x-3)*(2*x+1))*(x*x-x)^2 := by
  unfold step
  noncomm_ring

theorem idempotent_aux (n : ℕ) (x : R) (h : (x*x-x)^(2^n : ℕ) = 0) :
    IsIdempotentElem (correct x n) := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,pow_one] at h
    exact sub_eq_zero.mp h
  | succ n ih =>
    rw [correct]
    apply ih
    have hc : Commute ((2*x-3)*(2*x+1)) ((x*x-x)^2) := by
      unfold Commute SemiconjBy
      noncomm_ring
    rw [step_error,hc.mul_pow,← pow_mul,← pow_succ',h,mul_zero]

theorem idempotent (x : R) (n : ℕ) (h : (x*x-x)^n = 0) :
    IsIdempotentElem (correct x n) :=
  idempotent_aux n x (pow_eq_zero_of_le (Nat.lt_two_pow_self (n := n)).le h)

theorem step_fixed (x : R) (hx : IsIdempotentElem x) : step x = x := by
  calc step x = 3*(x*x) - 2*((x*x)*x) := by unfold step; noncomm_ring
       _ = x := by rw [hx.eq,hx.eq]; noncomm_ring

theorem mapped (φ : R →+* S) (x : R) (n : ℕ) (h : IsIdempotentElem (φ x)) :
    φ (correct x n) = φ x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e : φ (step x) = φ x := by
      unfold step
      rw [map_mul,map_mul,map_sub,map_mul,
        show φ (3:R) = 3 from map_natCast φ 3,show φ (2:R) = 2 from map_natCast φ 2]
      exact step_fixed _ h
    exact (ih (step x) (by rwa [e])).trans e

theorem factor_right (x : R) (n : ℕ) : ∃ t, correct x n = x*t := by
  induction n generalizing x with
  | zero => exact ⟨1,(mul_one x).symm⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (step x)
    refine ⟨x*((3-2*x)*t),?_⟩
    rw [correct,ht,step,mul_assoc,mul_assoc]

theorem factor_left (x : R) (n : ℕ) : ∃ t, correct x n = t*x := by
  induction n generalizing x with
  | zero => exact ⟨1,(one_mul x).symm⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (step x)
    refine ⟨t*((3-2*x)*x),?_⟩
    rw [correct,ht,step]
    noncomm_ring

theorem preserve (P : R → Prop) (h : ∀ x, P x → P (step x)) (x : R) (hx : P x)
    (n : ℕ) : P (correct x n) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih _ (h x hx)

theorem congruent (x : R) (n : ℕ) : ∃ t, correct x n - x = (x*x-x)*t := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp [correct]⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (step x)
    refine ⟨(x*x-x) * ((2*x-3)*(2*x+1)) * t + (1-2*x),?_⟩
    rw [correct,← sub_add_sub_cancel _ (step x) x,ht,step_error]
    unfold step
    noncomm_ring

end Nilsson.Projector
