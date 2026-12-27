import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
A concrete mixed graph. The bridge is a single edge with two allowed directions.
Other edges are directed. A configuration gives one Boolean state to each edge.
-/
namespace BHK

inductive V
  | s | t | u | v | a | b
deriving Fintype, DecidableEq

inductive E
  | X | Y | stA | stB | ua | vb | bridge
deriving Fintype, DecidableEq

open E V

/-- The oriented incidences of this particular six-vertex graph. -/
inductive Arc : V → E → V → Prop
  | su : Arc s X u
  | tv : Arc t Y v
  | sa : Arc s stA a
  | tb : Arc t stB b
  | ua : Arc u E.ua a
  | vb : Arc v E.vb b
  | uv : Arc u bridge v
  | vu : Arc v bridge u

abbrev Config := E → Bool

/-- Reachability from a vertex by a finite open path, allowing the empty path. -/
inductive Reach (ω : Config) (r : V) : V → Prop
  | refl : Reach ω r r
  | step {x y : V} {e : E} : Reach ω r x → Arc x e y → ω e = true → Reach ω r y

/-- Edges traversable from a vertex along open paths. -/
def cluster (ω : Config) (r : V) : Set E :=
  {e | ∃ x y, Reach ω r x ∧ Arc x e y ∧ ω e = true}

/-- Vertices incident to at least one edge in the given set. -/
def vertices (A : Set E) : Set V :=
  {z | ∃ e ∈ A, ∃ x y, Arc x e y ∧ (z = x ∨ z = y)}

def Q (ω : Config) : Prop :=
  Disjoint (vertices (cluster ω s)) (vertices (cluster ω t))

theorem reachable {ω : Config} {r z : V}
    (h : z ∈ vertices (cluster ω r)) : Reach ω r z := by
  obtain ⟨e, ⟨x, y, hx, arc, ho⟩, w, k, arc', hz⟩ := h
  have hy : Reach ω r y := hx.step arc ho
  have : z = x ∨ z = y := by
    cases arc <;> cases arc' <;> simp_all [or_comm]
  rcases this with rfl | rfl <;> assumption

theorem reached_mem {ω : Config} {r z : V}
    (h : Reach ω r z) (hne : z ≠ r) : z ∈ vertices (cluster ω r) := by
  cases h with
  | refl => exact (hne rfl).elim
  | @step x _ e hx arc ho =>
    exact ⟨e, ⟨x, z, hx, arc, ho⟩, x, z, arc, Or.inr rfl⟩

theorem x_iff (ω : Config) : X ∈ cluster ω s ↔ ω X = true := by
  constructor
  · rintro ⟨_, _, _, _, h⟩; exact h
  · intro h; exact ⟨s, u, .refl, .su, h⟩

theorem y_iff (ω : Config) : Y ∈ cluster ω t ↔ ω Y = true := by
  constructor
  · rintro ⟨_, _, _, _, h⟩; exact h
  · intro h; exact ⟨t, v, .refl, .tv, h⟩

end BHK
