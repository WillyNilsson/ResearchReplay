import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# CycleSupertrace

Algebraic core of two statements in the source (cycle.tex, Sections 7a and 7b).

1. Trial-connection invariance at the infinitesimal level. `A` is an arbitrary
   associative ring and `F = D^2 + h` with `D * h = h * D`. Then
   `(D f + f D) F = D (f F) + (f F) D` and `F (D f + f D) = D (F f) + (F f) D`.
   We consider a trace `Tr`, an additive map, together with an abstract parity
   (predicates `Od` and `Ev` that are closed under the usual graded rules).
   Suppose `Tr` kills the graded commutators `D x + x D` for odd `x`. This is the
   paper's `Tr[D, x] = 0`, which the paper obtains by integration by parts. That
   analytic input is taken as a hypothesis here. Under these assumptions
   `Tr((D f + f D) F + F (D f + f D)) = 0` for odd `f` and even `h`.

2. Idempotent lifting by `e = 3 z^2 - 2 z^3` in any (possibly noncommutative)
   ring. We have the exact identities `e^2 - e = (z^2 - z)^2 (4 z^2 - 4 z - 3)`
   and `e - z = (1 - 2 z)(z^2 - z)`. Hence `(z^2 - z)^2 = 0` implies that
   `e` is idempotent.
-/

namespace CycleSupertrace

/-- Left identity: `(D f + f D) F = D (f F) + (f F) D` for `F = D^2 + h`, `[D,h]=0`. -/
theorem anticomm_left {A : Type*} [Ring A] (D h f : A) (hDh : D * h = h * D) :
    (D * f + f * D) * (D ^ 2 + h) = D * (f * (D ^ 2 + h)) + (f * (D ^ 2 + h)) * D := by
  calc (D * f + f * D) * (D ^ 2 + h)
        = D * f * D ^ 2 + D * f * h + f * D ^ 3 + f * (D * h) := by noncomm_ring
    _ = D * f * D ^ 2 + D * f * h + f * D ^ 3 + f * (h * D) := by rw [hDh]
    _ = D * (f * (D ^ 2 + h)) + (f * (D ^ 2 + h)) * D := by noncomm_ring

/-- Right identity: `F (D f + f D) = D (F f) + (F f) D` for `F = D^2 + h`, `[D,h]=0`. -/
theorem anticomm_right {A : Type*} [Ring A] (D h f : A) (hDh : D * h = h * D) :
    (D ^ 2 + h) * (D * f + f * D) = D * ((D ^ 2 + h) * f) + ((D ^ 2 + h) * f) * D := by
  calc (D ^ 2 + h) * (D * f + f * D)
        = D ^ 3 * f + h * D * f + (D ^ 2 + h) * f * D := by noncomm_ring
    _ = D ^ 3 * f + D * h * f + (D ^ 2 + h) * f * D := by rw [← hDh]
    _ = D * ((D ^ 2 + h) * f) + ((D ^ 2 + h) * f) * D := by noncomm_ring

/-- Scope: algebraic infinitesimal invariance. The trace hypothesis `hTr`
(`Tr[D,x]=0` for odd `x`) isolates the analytic integration-by-parts input of
the paper. -/
theorem trace_vanishes {A M : Type*} [Ring A] [AddCommGroup M] (Tr : A →+ M)
    (Od Ev : A → Prop)
    (hOE : ∀ x y, Od x → Ev y → Od (x * y))
    (hEO : ∀ x y, Ev x → Od y → Od (x * y))
    (hOO : ∀ x y, Od x → Od y → Ev (x * y))
    (hEadd : ∀ x y, Ev x → Ev y → Ev (x + y))
    (hOadd : ∀ x y, Od x → Od y → Od (x + y))
    (D h f : A) (hD : Od D) (hh : Ev h) (hf : Od f) (hDh : D * h = h * D)
    (hTr : ∀ x, Od x → Tr (D * x + x * D) = 0) :
    Tr ((D * f + f * D) * (D ^ 2 + h) + (D ^ 2 + h) * (D * f + f * D)) = 0 := by
  have hF : Ev (D ^ 2 + h) := by
    rw [pow_two]
    exact hEadd _ _ (hOO _ _ hD hD) hh
  have key : (D * f + f * D) * (D ^ 2 + h) + (D ^ 2 + h) * (D * f + f * D)
      = D * (f * (D ^ 2 + h) + (D ^ 2 + h) * f)
        + (f * (D ^ 2 + h) + (D ^ 2 + h) * f) * D := by
    rw [anticomm_left D h f hDh, anticomm_right D h f hDh]
    noncomm_ring
  rw [key]
  exact hTr _ (hOadd _ _ (hOE _ _ hf hF) (hEO _ _ hF hf))

/-- Exact identity: `e^2 - e = (z^2-z)^2 (4z^2-4z-3)` for `e = 3z^2-2z^3`. -/
theorem idem_defect {R : Type*} [Ring R] (z : R) :
    (3 * z ^ 2 - 2 * z ^ 3) * (3 * z ^ 2 - 2 * z ^ 3) - (3 * z ^ 2 - 2 * z ^ 3)
      = (z ^ 2 - z) ^ 2 * (4 * z ^ 2 - 4 * z - 3) := by
  noncomm_ring

/-- Exact identity: `e - z = (1 - 2z)(z^2 - z)`, so `e - z` lies in the ideal of `z^2-z`. -/
theorem lift_difference {R : Type*} [Ring R] (z : R) :
    (3 * z ^ 2 - 2 * z ^ 3) - z = (1 - 2 * z) * (z ^ 2 - z) := by
  noncomm_ring

/-- Scope: idempotent lifting in any ring. If `(z^2-z)^2 = 0` then `e = 3z^2-2z^3`
is idempotent, and `e - z = (1-2z)(z^2-z)`. -/
theorem idempotent_lift {R : Type*} [Ring R] (z : R) (hz : (z ^ 2 - z) ^ 2 = 0) :
    (3 * z ^ 2 - 2 * z ^ 3) * (3 * z ^ 2 - 2 * z ^ 3) = 3 * z ^ 2 - 2 * z ^ 3 ∧
    (3 * z ^ 2 - 2 * z ^ 3) - z = (1 - 2 * z) * (z ^ 2 - z) := by
  refine ⟨?_, lift_difference z⟩
  have h := idem_defect z
  rw [hz, zero_mul] at h
  exact sub_eq_zero.mp h

end CycleSupertrace

#print axioms CycleSupertrace.anticomm_left
#print axioms CycleSupertrace.trace_vanishes
#print axioms CycleSupertrace.idempotent_lift
