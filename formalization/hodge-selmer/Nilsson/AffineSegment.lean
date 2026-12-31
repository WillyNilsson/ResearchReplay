module

public import Nilsson.AffineNetwork
import Mathlib.Tactic.Ring

/-!
The relation of points and coefficients under changes of chart.
Horizontal coefficients are fixed and every horizontal displacement
is integral. The diagonal cubical period of a straight segment is
computed from the two changes of chart and the actual real length.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

variable {m : ℕ}

inductive Charts (τ : Fin m → ℝ) :
    N m → Tangent ℚ m → N m → Tangent ℚ m → Cells ℚ m → Prop
  | stay (x v) : Charts τ x v x v 0
  | horizontal (i x v) : Charts τ x v (deckG τ i x) (shiftG i v) (put (g i) v)
  | vertical (i x v) : Charts τ x v (deckK i x) v (put (k i) v)
  | reverse {x y v w A} : Charts τ x v y w A → Charts τ y w x v (-A)
  | concat {x y z v w u A B} : Charts τ x v y w A → Charts τ y w z u B →
      Charts τ x v z u (A+B)

variable {τ : Fin m → ℝ} {x y : N m} {v w : Tangent ℚ m} {A : Cells ℚ m}

theorem Charts.route (h : Charts τ x v y w A) : Route τ x v y w A := by
  induction h with
  | stay x v =>
    have e : straight x 0 v = x := by funext l; simp [straight]
    simpa only [e] using Route.move (τ := τ) x 0 v
  | horizontal => exact .horizontal _ _ _
  | vertical => exact .vertical _ _ _
  | reverse _ ih => exact .reverse ih
  | concat _ _ ih ih' => exact .concat ih ih'

def SameFiber (x y : N m) := ∀ i, ∃ n : ℤ, y (g i) = x (g i) + n

theorem SameFiber.refl (x : N m) : SameFiber x x := fun _ => ⟨0,by simp⟩

theorem SameFiber.symm (h : SameFiber x y) : SameFiber y x := by
  intro i
  obtain ⟨n,hn⟩ := h i
  exact ⟨-n,by rw [hn,Int.cast_neg,add_neg_cancel_right]⟩

theorem SameFiber.trans {z : N m} (h : SameFiber x y) (h' : SameFiber y z) :
    SameFiber x z := by
  intro i
  obtain ⟨n,hn⟩ := h i
  obtain ⟨t,ht⟩ := h' i
  exact ⟨n+t,by rw [ht,hn,Int.cast_add,add_assoc]⟩

theorem Charts.fiber (h : Charts τ x v y w A) : SameFiber x y := by
  induction h with
  | stay => exact SameFiber.refl _
  | horizontal j x v =>
    intro i
    refine ⟨if i = j then 1 else 0,?_⟩
    rw [deckG,Pi.add_apply,action_g,displacement_g]
    split <;> simp
  | vertical j x v =>
    intro i
    exact ⟨0,by simp [deckK,g,k]⟩
  | reverse _ ih => exact ih.symm
  | concat _ _ ih ih' => exact ih.trans ih'

theorem Charts.period (h : Charts τ x v y w A) (i : Fin m) :
    w (g i) = v (g i) ∧ (A (g i,g i) : ℝ) = y (g i) * w (g i) - x (g i) * v (g i) := by
  induction h with
  | stay => simp
  | horizontal j x v =>
    have e : shiftG j v (g i) = v (g i) := by simp [shiftG]
    refine ⟨e,?_⟩
    rw [e,deckG,Pi.add_apply,action_g,displacement_g]
    by_cases h : i = j
    · subst j; simp [put]; ring
    simp [put,g,h]
  | vertical j x v => simp [deckK,put,g,k]
  | reverse _ ih =>
    refine ⟨ih.1.symm,?_⟩
    rw [Pi.neg_apply,Rat.cast_neg,ih.2,neg_sub]
  | concat _ _ ih ih' =>
    refine ⟨ih'.1.trans ih.1,?_⟩
    rw [Pi.add_apply,Rat.cast_add,ih.2,ih'.2]
    ring

/-- An edge in a common developing chart with positive time, with
optional changes of chart on both sides. A tangent coefficient already
includes the edge weight. -/
structure Segment (τ : Fin m → ℝ) (x : N m) (v : Tangent ℚ m) (y : N m)
    (w : Tangent ℚ m) (A : Cells ℚ m) where
  start : N m
  direction : Tangent ℚ m
  time : ℝ
  positive : 0 < time
  incoming : Cells ℚ m
  outgoing : Cells ℚ m
  left : Charts τ x v start direction incoming
  right : Charts τ (straight start time direction) direction y w outgoing
  total : A = incoming + outgoing

namespace Segment
variable (S : Segment τ x v y w A)

theorem route (S : Segment τ x v y w A) : Route τ x v y w A := by
  have h := (S.left.route.concat (Route.move _ S.time _)).concat S.right.route
  rw [add_zero,← S.total] at h
  exact h

theorem energy (i : Fin m) :
    S.time * (S.direction (g i) : ℝ)^2 =
      y (g i) * w (g i) - x (g i) * v (g i) - (A (g i,g i) : ℝ) := by
  rw [congrFun S.total (g i,g i),Pi.add_apply,Rat.cast_add,(S.left.period i).2,(S.right.period i).2]
  unfold straight
  ring

theorem interior (hz : ∀ i, S.direction (g i) = 0) (t : ℝ) :
    SameFiber x (straight S.start t S.direction) := by
  apply S.left.fiber.trans
  intro i
  exact ⟨0,by simp [straight,hz]⟩

theorem endpoints (hz : ∀ i, S.direction (g i) = 0) : SameFiber x y :=
  (S.interior hz S.time).trans S.right.fiber

end Segment
end Nilsson.Affine
