import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

def shifts (P H : Set ℝ) (t : ℝ) : Prop :=
  ∀ x : ℝ, ∃ a ∈ P, x+t*a ∈ H

def covers (P H : Set ℝ) (s d : ℝ) : Prop :=
  ∀ t ∈ Icc s (s+d), shifts P H t

end PerfectCopies
