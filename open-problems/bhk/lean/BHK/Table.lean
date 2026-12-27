import BHK.Probability
import BHK.Event

noncomputable section
namespace BHK
open E

def outcomes (x y : Bool) : E → Bool → Prop
  | X => fun b => b = x
  | Y => fun b => b = y
  | _ => fun _ => True

def restricted (x y : Bool) : E → Bool → Prop
  | X => fun b => b = x
  | Y => fun b => b = y
  | bridge => fun b => b ∧ (x ∨ y)
  | stA | ua => fun b => x ∨ b
  | stB | vb => fun b => y ∨ b

def matchPair (x y : Bool) (ω : Config) : Prop := ω X = x ∧ ω Y = y

theorem outcomes_iff (x y : Bool) (ω : Config) :
    matchPair x y ω ↔ ∀ e, outcomes x y e (ω e) := by
  simp [forall_e, outcomes, matchPair]

theorem restricted_iff (x y : Bool) (ω : Config) :
    matchPair x y ω ∧ collision ω ↔ ∀ e, restricted x y e (ω e) := by
  rw [forall_e]
  by_cases h : ω X = x
  · by_cases k : ω Y = y
    · cases x <;> cases y <;> simp [restricted, matchPair, collision, h, k] <;> tauto
    · simp [restricted, matchPair, k]
  · simp [restricted, matchPair, h]

def table (p : E → ℝ) (x y : Bool) : ℝ :=
  mass p (fun ω => matchPair x y ω ∧ Q ω)

def avoid (p : E → ℝ) : Bool → Bool → ℝ
  | false, false => 1
  | false, true => 1 - p bridge * p ua * p stA
  | true, false => 1 - p bridge * p vb * p stB
  | true, true => 1 - p bridge

theorem table_eq (p : E → ℝ) (x y : Bool) :
    table p x y = face (p X) x * face (p Y) y * avoid p x y := by
  unfold table
  simp only [Q_iff]
  rw [mass_remove, mass_congr (outcomes_iff x y), mass_congr (restricted_iff x y),
    law, law, prod_e, prod_e]
  cases x <;> cases y <;> simp [outcomes, restricted, face, avoid] <;> ring

end BHK
