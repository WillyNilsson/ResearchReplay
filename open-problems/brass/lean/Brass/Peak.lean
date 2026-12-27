import Brass.Extract

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Filter

abbrev Eight (E : Type*) := Idx → Bool → E

def Peak (v : Eight E) (i : Idx) (b : Bool) (f : Form E) : Prop :=
  ∀ j c, i ≠ j ∨ b ≠ c → f (v j c) < f (v i b)

/-- External input Ziegler, Hexagon 2612.08598, Proposition 5.3.
No strictly antipodal graph in this space contains a K_{2,2,2,2}. -/
def NoStrict (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ¬ ∃ v : Eight E,
    (∀ i b j c, v i b = v j c → i = j ∧ b = c) ∧
    ∀ i j, i ≠ j → ∀ b c, ∃ f : Form E, Peak v i b f ∧ Peak v j c (-f)

theorem eventualPeak {v : Eight E} {i : Idx} {b : Bool} {f g : Form E}
    (hi : ∀ j c, f (v j c) ≤ f (v i b))
    (cross : ∀ j c, i ≠ j → f (v j c) < f (v i b))
    (own : ∀ c, b ≠ c → g (v i c) < g (v i b)) :
    ∀ᶠ (r : ℝ) in atTop, Peak v i b (r • f + g) := by
  unfold Peak
  refine eventually_all.mpr fun j => eventually_all.mpr fun c => ?_
  by_cases ne : i = j
  · subst j
    refine (eventually_gt_atTop (0 : ℝ)).mono fun r hr h => ?_
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hi i c) hr.le)
      (own c (h.resolve_left (by simp)))
  have t := sub_pos.mpr (cross j c ne)
  refine (eventually_gt_atTop ((g (v j c)-g (v i b))/(f (v i b)-f (v j c)))).mono ?_
  intro r hr _
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linarith [(div_lt_iff₀ t).mp hr]

def aim (b : Bool) (u : Form E) : Form E := if b then u else -u

theorem aim_hit {a : Duet E} {u : Form E} (h : u a.dir = 1) (b c : Bool) (ne : b ≠ c) :
    aim b u (a.atBit c) < aim b u (a.atBit b) := by
  simp [Duet.dir] at h
  cases b <;> cases c <;> simp [aim,Duet.atBit] at * <;> linarith

theorem aim_flat {a : Duet E} {u : Form E} (h : u a.dir = 0) (b c d : Bool) :
    aim b u (a.atBit c) = aim b u (a.atBit d) := by
  simp [Duet.dir] at h
  cases b <;> cases c <;> cases d <;> simp [aim,Duet.atBit] <;> linarith

end Brass
