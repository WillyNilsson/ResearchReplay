module

public import Nilsson.QuadraticControls

/-!
At q = 2, the direct quadratic estimate replaces the analytic
tensor input. At larger depth, use the general digit theorem.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Selmer Digits Module Obstruction Weighted
open scoped Classical fwdDiff
attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a

variable {J : Type} [Fintype J] [DecidableEq J] {I : J → Type} [∀ t, LinearOrder (I t)]
  [∀ t, Fintype (I t)]

variable {L : ℕ}

theorem controls_at_depth (inverse : 0 < L → TensorInverse)
    (P : ∀ t, Plan (I t) (L+2)) :
    ∃ n : ℕ, ∀ (W : J → Type) [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
      [∀ t, Fintype (W t)], (∀ t, n ≤ finrank F (W t)) →
      ∀ b : Output W, (∀ t A B, b t A B = b t B A) → (∀ t A, b t A A = (A t).val) →
      ∃ ω : Sample I W, ∀ (B : Type) [Fintype B] [DecidableEq B]
        (Y : Bits B → ∀ t, Fiber (I t) (L+2))
        (f : ↥(allowed I W (fun t => (ω t).val)) →ₗ[F] Bits B),
      let M (p : Entries P) (x : Bits B) := (Y x p.1).S.M p.2.val.1 p.2.val.2
      (∀ p, Good (fun x => (↑(2 * M p x) : R (L+3)))) →
      (∀ p x, 2 ∣ M p x) →
      (∀ (p : Entries P) x y,
        (↑(Δ_[f x] (Δ_[f y] (fun s => (↑(M p s / 2) : ℤ))) 0) : F) =
          b p.1 x.val y.val ((ω p.1).val p.2.val.1) ((ω p.1).val p.2.val.2)) →
      (∀ x t i k, k < i → (P t).d i = 0 →
        (Y x t).S.M k i ≡ (P t).entry k i [MOD 2]) →
      ∃ x, ∀ t, (P t).success (Y x t) := by
  by_cases h : 0 < L
  · exact joint_controls (inverse h) P
  obtain rfl : L = 0 := by omega
  obtain ⟨n,hn⟩ := quadratic_controls P
  refine ⟨n,?_⟩
  intro W _ _ _ dim b hs hd
  obtain ⟨ω,hω⟩ := hn W dim b hs hd
  refine ⟨ω,?_⟩
  intro B _ _ Y f M _ he hm hf
  obtain ⟨x,hx⟩ := hω (fun a => Y (f a)) (fun p a => he p (f a))
    (fun p a b => by
      dsimp only
      rw [map_add,map_zero]
      simpa only [M,fwdDiff,Int.cast_sub,Int.cast_natCast,zero_add] using hm p a b)
    (fun a => hf (f a))
  exact ⟨f x,hx⟩

end Nilsson.Hessian
