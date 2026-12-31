module

public import Nilsson.WeightedBridge
public import Nilsson.Transfer

/-! Composition of the random subspace lemma, the polynomial theorem and
the entire-group deduction. The only rank selection is internal. -/
@[expose] public section
noncomputable section
namespace Nilsson.Weighted
open Selmer Digits Module Obstruction
open scoped fwdDiff Classical
attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a

variable {J : Type} [Fintype J] [DecidableEq J] {I : J → Type} [∀ t, LinearOrder (I t)]
  [∀ t, Fintype (I t)] {L : ℕ}

def upper (P : ∀ t, Plan (I t) (L+2)) : Entries P ↪ Entry I where
  toFun p := ⟨p.1, ⟨p.2.val,p.2.property.1⟩⟩
  inj' := by
    rintro ⟨j,p⟩ ⟨k,q⟩ h
    have e : j = k := congrArg Sigma.fst h
    subst k
    have h' := eq_of_heq (Sigma.mk.inj h).2
    have hp := congrArg Subtype.val h'
    exact congrArg (Sigma.mk j) (Subtype.ext hp)

/-- The selected tuple works for any weighted family satisfying the mixed
difference identity on the permitted directions, including elementary test
rows. No assumption on ranks or on a solution of a prescription is made. -/
theorem joint_controls (inverse : TensorInverse) (P : ∀ t, Plan (I t) (L+2)) :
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
  obtain ⟨r, hr⟩ := joint_prescription (I' := I) inverse (Fintype.card (Entries P)) L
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
