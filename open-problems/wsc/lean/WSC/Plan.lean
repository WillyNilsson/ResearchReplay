import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted choices of variable length

A plan is a well-founded tree. Each node picks an index through the
same free ultrafilter and assigns it a nonnegative rational weight.
The weights are announced before the choice is made. Lists of past
choices are stored newest first.
-/
noncomputable section
open Set Filter
namespace WSC

abbrev Atom := ℕ × ℚ≥0
abbrev Trace := List Atom
abbrev Law := Ultrafilter Trace

def U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)

theorem tailU (b : ℕ) : ∀ᶠ i in U, b < i :=
  (eventually_gt_atTop b).filter_mono (Ultrafilter.of_le _)

inductive Plan
| stop
| ask (w : ℚ≥0) (k : ℕ → Plan)

namespace Plan

def run : Plan → Trace → Law
| stop, x => pure x
| ask w k, x => U >>= fun i ↦ (k i).run ((i,w)::x)

theorem at_stop {x : Trace} {P : Trace → Prop} :
    (∀ᶠ z in stop.run x, P z) ↔ P x := Iff.rfl

theorem at_ask {x : Trace} {P : Trace → Prop} {w : ℚ≥0} {k : ℕ → Plan} :
    (∀ᶠ z in (ask w k).run x, P z) ↔ ∀ᶠ i in U, ∀ᶠ z in (k i).run ((i,w)::x), P z :=
  Iff.rfl

theorem extra (T : Plan) (x y : Trace) (P : Trace → Prop) :
    (∀ᶠ z in T.run (y ++ x), P z) ↔ ∀ᶠ z in T.run y, P (z ++ x) := by
  induction T generalizing y with
  | stop => exact Iff.rfl
  | ask w k ih =>
    rw [at_ask,at_ask]
    exact eventually_congr (Eventually.of_forall fun i ↦ ih i ((i,w)::y))

theorem append (T : Plan) (x : Trace) (P : Trace → Prop) :
    (∀ᶠ z in T.run x, P z) ↔ ∀ᶠ z in T.run [], P (z ++ x) := T.extra x [] P

/-- Concatenate plans, letting the second plan depend on the first output. -/
def chain : Plan → (Trace → Plan) → Trace → Plan
| stop, g, x => g x
| ask w k, g, x => ask w (fun i ↦ (k i).chain g ((i,w)::x))

theorem chain_ae (T : Plan) (g : Trace → Plan) (x : Trace) (P : Trace → Prop) :
    (∀ᶠ z in (T.chain g x).run x, P z) ↔
      ∀ᶠ y in T.run x, ∀ᶠ z in (g y).run y, P z := by
  induction T generalizing x with
  | stop => exact Iff.rfl
  | ask w k ih =>
    rw [chain, at_ask,at_ask]
    exact eventually_congr (Eventually.of_forall fun i ↦ ih i ((i,w)::x))

/-- Whichever plan we use, all fresh indices exceed any fixed threshold. -/
theorem late (T : Plan) (b : ℕ) (x : Trace) (hx : ∀ a ∈ x, b < a.1) :
    ∀ᶠ z : Trace in T.run x, ∀ a ∈ z, b < a.1 := by
  induction T generalizing x with
  | stop => exact at_stop.mpr hx
  | ask w k ih =>
    rw [at_ask]
    filter_upwards [tailU b] with i hi
    apply ih
    simpa using And.intro hi hx

end Plan
end WSC
