module

public import Nilsson.DiagonalDigits
public import Nilsson.Realization

/-!
Joint matrix realization from the finite diagonal estimate and
the simultaneous high-rank subspaces of the obstruction tensors.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Selmer

open Nilsson.Digits Module
attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a

variable {J : Type} [Fintype J] {I' : J → Type} [∀ t, LinearOrder (I' t)]
  [∀ t, Fintype (I' t)]

/-- The same bit choice works for all twists, all radical columns and all
earlier rows, including elementary rows. The uniform cutoff depends only
on the number of selected entries and the number of digits. -/
theorem all_prescription (d L : ℕ) :
    ∃ r : ℕ, ∀ (P : ∀ t, Plan (I' t) (L+2)),
      Fintype.card (Entries P) = d →
      ∀ (B : Type) [Fintype B] [DecidableEq B]
        (Y : (B → ZMod 2) → ∀ t, Fiber (I' t) (L+2))
        (Q : Entries P → ℕ → MvPolynomial B ℤ)
        (hp : ∀ p j, j ≤ L → (Q p j).totalDegree ≤ j+2),
      (∀ a : Entries P → ZMod 2, a ≠ 0 → r < finrank (ZMod 2)
        (LinearMap.range (∑ i, a i • polar
          (BitPoly.of_coordinates (Q i 0) (hp i 0 (Nat.zero_le _)))))) →
      (∀ x t i k, k < i → (P t).d i = 0 →
        (Y x t).S.M k i ≡ (P t).entry k i [MOD 2]) →
      (∀ x t (p : (P t).selected), (Y x t).S.M p.val.1 p.val.2 ≡
        2 * (value L (Q ⟨t,p⟩) x).val [MOD 2^(L+2)]) →
      ∃ x, ∀ t, (P t).success (Y x t) := by
  obtain ⟨r, hr⟩ := all_digits_polynomial d L
  refine ⟨r, ?_⟩
  intro P hd B _ _ Y Q hp rank h0 h
  let z : Entries P → ZMod (2^(L+1)) :=
    fun p => ↑((P p.1).entry p.2.val.1 p.2.val.2 / 2)
  obtain ⟨x, hx⟩ := hr B _ hd Q hp rank z
  refine ⟨x, fun t => (P t).sufficient_divided (Y x t) (h0 x t) ?_⟩
  intro p
  apply (h x t p).trans
  let u := (P t).entry p.val.1 p.val.2 / 2
  have he : value L (Q ⟨t,p⟩) x = ↑u := hx ⟨t,p⟩
  rw [he, ZMod.val_natCast, pow_succ' 2 (L+1)]
  exact (Nat.mod_modEq u (2^(L+1))).mul_left' 2

end Nilsson.Selmer

namespace Nilsson.Weighted
open Selmer Digits Module Obstruction
open scoped fwdDiff Classical
attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a

variable {J : Type} [Fintype J] [DecidableEq J] {I : J → Type} [∀ t, LinearOrder (I t)]
  [∀ t, Fintype (I t)] {L : ℕ}

/-- The selected tuple works for any weighted family satisfying the mixed
difference identity on the permitted directions, including elementary test
rows. No assumption on ranks or on a solution of a prescription is made. -/
theorem all_controls (P : ∀ t, Plan (I t) (L+2)) :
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
  obtain ⟨r, hr⟩ := all_prescription (I' := I) (Fintype.card (Entries P)) L
  obtain ⟨n, hn⟩ := exists_good I r
  refine ⟨n, ?_⟩
  intro W _ _ _ dim b hs hd
  obtain ⟨ω,hω⟩ := hn W dim b hs hd
  refine ⟨ω, ?_⟩
  intro B _ _ Y f M good even hmix h0
  choose Q hp hQ lowbit using fun p => selected_entry (M p) (good p) (even p)
  refine hr P rfl B Y Q hp ?_ h0 (fun x t p => hQ ⟨t,p⟩ x)
  intro a ha
  refine transfer_rank I W b (fun t => (ω t).val) r hω (upper P)
    (fun p => polar (BitPoly.of_coordinates (Q p 0) (hp p 0 (Nat.zero_le _)))) f ?_ a ha
  intro p x y
  change _ = b p.1 x.val y.val ((ω p.1).val p.2.val.1) ((ω p.1).val p.2.val.2)
  rw [polar_apply, ← hmix]
  simp only [fwdDiff, Int.cast_sub, Int.cast_natCast, lowbit]
  rfl

end Nilsson.Weighted

