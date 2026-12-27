import Layers.Fusion

/-!
# Couplings of well-founded choices

A coupling can advance either of its two coordinates at every step.
The next choice is allowed to depend on the whole past. In particular
there need be no finite upper bound for the length of an execution.
-/
noncomputable section
open Set Filter
namespace Layers

inductive Couple {α β : Type} (R : α → β → Prop) :
    Ultrafilter α → Ultrafilter β → Prop
| leaf {x y} : R x y → Couple R (pure x) (pure y)
| left {F : ℕ → Ultrafilter α} {G : Ultrafilter β} {A : Set ℕ} :
    (∀ᶠ n in U, n ∈ A) → (∀ n ∈ A, Couple R (F n) G) → Couple R (U >>= F) G
| right {F : Ultrafilter α} {G : ℕ → Ultrafilter β} {A : Set ℕ} :
    (∀ᶠ n in U, n ∈ A) → (∀ n ∈ A, Couple R F (G n)) → Couple R F (U >>= G)

namespace Couple
variable {α β γ δ : Type} {R : α → β → Prop} {F : Ultrafilter α} {G : Ultrafilter β}

theorem leftU {H : ℕ → Ultrafilter α} (h : ∀ᶠ n in U, Couple R (H n) G) :
    Couple R (U >>= H) G :=
  .left (A := {n | Couple R (H n) G}) h fun _ hn ↦ hn

theorem rightU {H : ℕ → Ultrafilter β} (h : ∀ᶠ n in U, Couple R F (H n)) :
    Couple R F (U >>= H) :=
  .right (A := {n | Couple R F (H n)}) h fun _ hn ↦ hn

theorem swap (h : Couple R F G) : Couple (fun y x ↦ R x y) G F := by
  induction h with
  | leaf hh => exact .leaf hh
  | left hs _ ih => exact .right hs ih
  | right hs _ ih => exact .left hs ih

theorem mono (h : Couple R F G) {S : α → β → Prop} (he : ∀ x y, R x y → S x y) :
    Couple S F G := by
  induction h with
  | leaf hh => exact .leaf (he _ _ hh)
  | left hs _ ih => exact .left hs ih
  | right hs _ ih => exact .right hs ih

theorem compose (h : Couple R F G) {a : α → Ultrafilter γ} {b : β → Ultrafilter δ}
    {S : γ → δ → Prop} (k : ∀ x y, R x y → Couple S (a x) (b y)) :
    Couple S (F >>= a) (G >>= b) := by
  induction h with
  | leaf hh => rw [LawfulMonad.pure_bind, LawfulMonad.pure_bind]; exact k _ _ hh
  | left hs _ ih =>
    rw [bind_assoc]
    exact .left hs ih
  | right hs _ ih =>
    rw [bind_assoc]
    exact .right hs ih

theorem project (h : Couple R F G) {P : α → Prop} (he : ∀ x y, R x y → P x) :
    ∀ᶠ x in F, P x := by
  induction h with
  | leaf hh => exact he _ _ hh
  | left hs _ ih => exact hs.mono ih
  | right hs _ ih => exact ih _ hs.exists.choose_spec

theorem mapLeft (h : Couple R F G) {a : α → γ} {S : γ → β → Prop}
    (k : ∀ x y, R x y → S (a x) y) : Couple S (F >>= fun x ↦ pure (a x)) G := by
  have hh := h.compose (a := fun x ↦ pure (a x)) (b := pure) (S := S)
    (fun x y h ↦ .leaf (k x y h))
  have hG : (G >>= pure) = G := by simp
  rw [hG] at hh
  exact hh

theorem mapRight (h : Couple R F G) {b : β → δ} {S : α → δ → Prop}
    (k : ∀ x y, R x y → S x (b y)) : Couple S F (G >>= fun y ↦ pure (b y)) :=
  (h.swap.mapLeft (S := fun y x ↦ S x y) (a := b) fun y x hh ↦ k x y hh).swap

end Couple
end Layers
