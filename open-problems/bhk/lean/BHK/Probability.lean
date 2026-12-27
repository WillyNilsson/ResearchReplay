import BHK.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace BHK
open E
open scoped Classical

def face (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def weight (p : E → ℝ) (ω : Config) : ℝ := ∏ e, face (p e) (ω e)

def mass (p : E → ℝ) (A : Config → Prop) : ℝ :=
  ∑ ω, if A ω then weight p ω else 0

def Valid (p : E → ℝ) : Prop := ∀ e, 0 ≤ p e ∧ p e ≤ 1

theorem weight_nonneg {p : E → ℝ} (h : Valid p) (ω : Config) : 0 ≤ weight p ω := by
  apply Finset.prod_nonneg
  intro i _
  unfold face
  split
  · exact (h i).1
  · exact sub_nonneg.mpr (h i).2

theorem sum_two {α : Type} [AddCommMonoid α] (f : Bool → α) :
    ∑ i, f i = f true + f false := by
  rw [show (Finset.univ : Finset Bool) = {true, false} from by decide]
  simp

/-- Each cylinder has the product law, including a free choice at any unspecified edge. -/
theorem law (p : E → ℝ) (h : E → Bool → Prop) :
    mass p (fun ω => ∀ e, h e (ω e)) =
    ∏ e, ((if h e true then p e else 0) + (if h e false then 1 - p e else 0)) := by
  let f (e : E) (b : Bool) : ℝ := if h e b then face (p e) b else 0
  trans ∏ e, ∑ b : Bool, f e b
  · rw [Fintype.prod_sum (κ := fun _ : E => Bool)]
    apply Finset.sum_congr rfl
    intro ω _
    simp only [f, Finset.prod_ite_zero, Finset.mem_univ, forall_const, weight]
  · apply Finset.prod_congr rfl
    intro e _
    rw [sum_two]
    simp [f, face]

theorem normalized (p : E → ℝ) : ∑ ω, weight p ω = 1 := by
  simpa [mass] using law p (fun _ _ => True)

theorem mass_congr {p : E → ℝ} {a b : Config → Prop}
    (h : ∀ ω, a ω ↔ b ω) : mass p a = mass p b :=
  congrArg _ (funext fun ω => propext (h ω))

theorem mass_remove (p : E → ℝ) (a b : Config → Prop) :
    mass p (fun ω => a ω ∧ ¬b ω) =
      mass p a - mass p (fun ω => a ω ∧ b ω) := by
  simp only [mass, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases ha : a ω <;> by_cases hb : b ω <;> simp [ha, hb]

theorem prod_e (f : E → ℝ) :
    ∏ i, f i = f X * (f Y * (f stA * (f stB * (f ua * (f vb * f bridge))))) := by
  have he : (Finset.univ : Finset E) = {X,Y,stA,stB,ua,vb,bridge} := by decide
  rw [he]
  simp

theorem forall_e (P : E → Prop) :
    (∀ e, P e) ↔ P X ∧ P Y ∧ P stA ∧ P stB ∧ P ua ∧ P vb ∧ P bridge := by
  exact ⟨fun h => ⟨h X, h Y, h stA, h stB, h ua, h vb, h bridge⟩,
    fun ⟨x, y, a, b, u, v, r⟩ i => by cases i <;> assumption⟩

end BHK
