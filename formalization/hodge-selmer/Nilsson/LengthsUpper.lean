module

public import Nilsson.DiagonalDigits
public import Nilsson.Realization

/-!
At any fixed parity the divided entry has the required weighted
expansion, even for an odd entry. This allows arbitrary joint targets
on the full strict upper triangles.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Weighted

open Selmer Digits Module Obstruction
open scoped fwdDiff Classical

theorem fixed_digit {L : ℕ} {B : Type} [Fintype B] [DecidableEq B] (M : Bits B → ℕ)
    (hf : Good (fun x => (↑(2 * M x) : R (L+3))))
    (a : ℕ) (he : ∀ x, M x ≡ a [MOD 2]) :
    ∃ Q : ℕ → MvPolynomial B ℤ, (∀ j, j ≤ L → (Q j).totalDegree ≤ j+2) ∧
      (∀ x, M x ≡ 2 * (value L Q x).val + a % 2 [MOD 2^(L+2)]) ∧
      ∀ x, (↑(M x / 2) : ZMod 2) = ↑(MvPolynomial.eval (liftBits x) (Q 0)) := by
  let N := fun x => 2 * (M x / 2)
  have rel (x : Bits B) : M x = N x + a % 2 := by
    have := he x
    unfold Nat.ModEq at this
    unfold N
    omega
  have hn : Good (fun x => (↑(2 * N x) : R (L+3))) := by
    convert hf.sub (Good.const (↑(2 * (a % 2)))) using 1
    funext x
    rw [rel,mul_add,Nat.cast_add,add_sub_cancel_right]
  obtain ⟨Q,hq,hv,hl⟩ := selected_entry N hn (fun x => dvd_mul_right _ _)
  refine ⟨Q,hq,fun x => ?_,fun x => ?_⟩
  · rw [rel]
    exact (hv x).add_right _
  · simpa only [N,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hl x

theorem prescribe {L : ℕ} {D B : Type} [Fintype D] [Fintype B] [DecidableEq B]
    (M : D → Bits B → ℕ) (z : D → ℕ)
    (hf : ∀ p, Good (fun x => (↑(2 * M p x) : R (L+3))))
    (he : ∀ p x, M p x ≡ z p [MOD 2])
    (hr : ∀ (Q : D → ℕ → MvPolynomial B ℤ)
      (hp : ∀ i j, j ≤ L → (Q i j).totalDegree ≤ j+2),
      (∀ i x, (↑(M i x / 2) : F) = ↑(MvPolynomial.eval (liftBits x) (Q i 0))) →
      ∀ a : D → F, a ≠ 0 → rankCut L (threshold (Fintype.card D) L) <
      finrank F (LinearMap.range (∑ i, a i • polar
        (BitPoly.of_coordinates (Q i 0) (hp i 0 (Nat.zero_le _)))))) :
    ∃ x, ∀ p, M p x ≡ z p [MOD 2^(L+2)] := by
  choose Q hp hQ low using fun p => fixed_digit (M p) (hf p) (z p) (he p)
  let P := fun i j (x : Bits B) => MvPolynomial.eval (liftBits x) (Q i j)
  let d := Fintype.card D
  have surj : Function.Surjective (output P L) := by
    apply surjective_of_bias_bound
    intro a ha
    have h := uniform_decay (by unfold threshold; positivity : 0 < threshold d L)
      L P (fun i j hj => BitPoly.of_coordinates _ (hp i j hj)) (hr Q hp low) a ha
    rw [Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    exact h.le
  obtain ⟨x,hx⟩ := surj (fun p => ↑(z p / 2))
  refine ⟨x,fun p => (hQ p x).trans ?_⟩
  have eq : value L (Q p) x = ↑(z p / 2) := congrFun hx p
  rw [eq,ZMod.val_natCast,pow_succ' 2 (L+1)]
  have h := ((Nat.mod_modEq (z p / 2) (2^(L+1))).mul_left' 2).add_right (z p % 2)
  rwa [show 2 * (z p / 2) + z p % 2 = z p by omega] at h

variable {J : Type} [Fintype J] [DecidableEq J]

theorem full_controls (I : J → Type) [∀ t, LinearOrder (I t)] [∀ t, Fintype (I t)] (L : ℕ) :
    ∃ n : ℕ, ∀ (W : J → Type) [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
      [∀ t, Fintype (W t)], (∀ t, n ≤ finrank F (W t)) →
      ∀ b : Output W, (∀ t A B, b t A B = b t B A) → (∀ t A, b t A A = (A t).val) →
      ∃ ω : Sample I W, ∀ (B : Type) [Fintype B] [DecidableEq B]
        (M : Entry I → Bits B → ℕ) (z : Entry I → ℕ)
        (f : ↥(allowed I W (fun t => (ω t).val)) →ₗ[F] Bits B),
      (∀ p, Good (fun x => (↑(2 * M p x) : R (L+3)))) →
      (∀ p x, M p x ≡ z p [MOD 2]) →
      (∀ (p : Entry I) x y,
        (↑(Δ_[f x] (Δ_[f y] (fun s => (↑(M p s / 2) : ℤ))) 0) : F) =
          b p.1 x.val y.val ((ω p.1).val p.2.val.1) ((ω p.1).val p.2.val.2)) →
      ∃ x, ∀ p, M p x ≡ z p [MOD 2^(L+2)] := by
  let r := rankCut L (threshold (Fintype.card (Entry I)) L)
  obtain ⟨n, hn⟩ := exists_good I r
  refine ⟨n, ?_⟩
  intro W _ _ _ dim b hs hd
  obtain ⟨ω,hω⟩ := hn W dim b hs hd
  refine ⟨ω, ?_⟩
  intro B _ _ M z f good parity hmix
  refine prescribe M z good parity ?_
  intro Q hp lowbit a ha
  refine transfer_rank I W b (fun t => (ω t).val) r hω (Function.Embedding.refl _)
    (fun p => polar (BitPoly.of_coordinates (Q p 0) (hp p 0 (Nat.zero_le _)))) f ?_ a ha
  intro p x y
  change _ = b p.1 x.val y.val ((ω p.1).val p.2.val.1) ((ω p.1).val p.2.val.2)
  rw [polar_apply, ← hmix]
  simp only [fwdDiff, Int.cast_sub, Int.cast_natCast, lowbit]
  rfl

end Nilsson.Weighted
