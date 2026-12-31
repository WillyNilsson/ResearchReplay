module

public import Nilsson.RelativeColumn

/-!
Mixed differences of tested entries with fixed parity depend only on differences
of the cochain residuals. The absolute residual at zero is unrestricted.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian.EntryData

open Obstruction Weighted Selmer Digits Module
open scoped Classical

attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a
  Rows.finite Source.uGroup Source.zGroup Source.uModule Source.zModule
  Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule
  EntryData.xGroup EntryData.yGroup

variable {C W : Type} [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]
  {Q : Source C W} {T : Switch Q.frame} {n : ℕ} {B : Type} {x y : W} {m : Bits B → ℕ}
    (P : EntryData Q T n B y x m)

theorem relative_selected [Fintype B] [DecidableEq B]
    (hu : ∀ s, ∃ z, P.residual s - P.residual 0 = (4 : ℕ) • z) :
    Good (fun s => (↑(2 * m s) : R (n+3))) ∧
    ∀ (g k : Bits B) (A B' : C), (∀ j, P.σ j g = Q.rows.χ j A) →
      (∀ j, P.σ j k = Q.rows.χ j B') →
      (∀ w, Q.test y (Q.rows.L A (Q.w w)) = 0) →
      (∀ w, Q.test y (Q.rows.L B' (Q.w w)) = 0) →
      (∀ w, Q.test w (Q.rows.L A (Q.w x)) = 0) →
      (∀ w, Q.test w (Q.rows.L B' (Q.w x)) = 0) →
      (↑(m (g+k) / 2) : F) - ↑(m g / 2) - (↑(m k / 2) - ↑(m 0 / 2)) =
        Q.frame.b A B' y x := by
  obtain ⟨hg,_,hm⟩ := P.relative.selected P.relative_lifts (fun s => by
    rw [relative_residual,relative_residual]
    change ∃ z : P.Y, P.residual s - P.residual 0 - (P.residual 0 - P.residual 0) = (4:ℕ) • z
    rw [sub_self,sub_zero]
    exact hu s)
  let c := (2^(n+2) - 1) * m 0
  have hs (s : Bits B) : relativeValue m n s / 2 = m s / 2 + (m 0 % 2 + c) / 2 := by
    have e := P.first s (hu s)
    change (m s + c) / 2 = _
    unfold Nat.ModEq at e
    omega
  refine ⟨?_,?_⟩
  · convert hg.sub (Good.const (↑(2 * c))) using 1
    funext s
    rw [relativeValue,mul_add,Nat.cast_add,add_sub_cancel_right]
  intro g k A B' hg hk hyA hyB hxA hxB
  have h := hm g k A B' hg hk hyA hyB hxA hxB
  simpa only [hs,Nat.cast_add,add_sub_add_right_eq_sub] using h

end Nilsson.Hessian.EntryData
