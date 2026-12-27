import Brass.Imports

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →ₗ[ℝ] ℝ

def Short (f : Form E) : Prop := ∀ x, f x ≤ ‖x‖

theorem norming (x : E) : ∃ f : Form E, Short f ∧ f x = ‖x‖ := by
  obtain ⟨f,h,hx⟩ := exists_dual_vector'' ℝ x
  refine ⟨f.toLinearMap, ?_, hx⟩
  intro y
  have t := f.le_opNorm y
  rw [Real.norm_eq_abs] at t
  exact (le_abs_self (f y)).trans (t.trans
    ((mul_le_mul_of_nonneg_right h (norm_nonneg y)).trans_eq (one_mul _)))

theorem Short.neg {f : Form E} (h : Short f) : Short (-f) := by
  intro x
  simpa using h (-x)

theorem Short.abs_le {f : Form E} (h : Short f) (x : E) : |f x| ≤ ‖x‖ := by
  exact _root_.abs_le.mpr ⟨neg_le.mp (h.neg x), h x⟩

/-- Unit difference in a quotient by a line, expressed by its norming forms. -/
structure QUnit (u x : E) : Prop where
  le : ∀ f : Form E, Short f → f u = 0 → f x ≤ 1
  eq : ∃ f : Form E, Short f ∧ f u = 0 ∧ f x = 1

variable {u x y : E}

theorem QUnit.neg (h : QUnit u x) : QUnit u (-x) := by
  constructor
  · intro f hf hu
    simpa using h.le (-f) hf.neg (by simp [hu])
  · obtain ⟨f,hf,hu,hx⟩ := h.eq
    exact ⟨-f,hf.neg,by simp [hu],by simp [hx]⟩

theorem QUnit.abs_le (h : QUnit u x) (f : Form E) (hf : Short f) (hu : f u = 0) :
    |f x| ≤ 1 :=
  _root_.abs_le.mpr ⟨by simpa using neg_le.mp (show -(f x) ≤ 1 by simpa using h.neg.le f hf hu),
    h.le f hf hu⟩

theorem QUnit.translate (h : QUnit u x) (t : ℝ) : QUnit u (x + t • u) := by
  constructor
  · intro f hf hu
    simpa [hu] using h.le f hf hu
  · obtain ⟨f,hf,hu,hx⟩ := h.eq
    exact ⟨f,hf,hu,by simp [hu,hx]⟩

theorem QUnit.ge (h : QUnit u x) : 1 ≤ ‖x‖ := by
  obtain ⟨f,hf,_,hx⟩ := h.eq
  exact hx.ge.trans (hf x)

theorem QUnit.nonzero (h : QUnit u x) : x ≠ 0 := by
  intro e
  have t := h.ge
  norm_num [e] at t

theorem QUnit.lineCoeff {t s : ℝ} (h : QUnit u x) (g : QUnit u (t • x + s • u)) :
    t = 1 ∨ t = -1 := by
  obtain ⟨f,hf,hu,hx⟩ := h.eq
  have e := g.abs_le f hf hu
  simp [hu,hx] at e
  obtain ⟨k,hk,hku,he⟩ := g.eq
  simp only [map_add,map_smul,hku,smul_eq_mul,mul_zero,add_zero] at he
  have lk := h.abs_le k hk hku
  have a : |t| = 1 := by
    refine le_antisymm e ?_
    have lb := mul_le_mul_of_nonneg_left lk (abs_nonneg t)
    rw [← abs_mul, he, abs_one, mul_one] at lb
    exact lb
  exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp a

/-- Difference parallel to the indicated direction. -/
def Along (u x : E) := ∃ t : ℝ, x = t • u

@[simp] theorem along_self (x : E) : Along x x := ⟨1,by simp⟩
@[simp] theorem along_zero (x : E) : Along x 0 := ⟨0,by simp⟩

theorem Along.symm (h : Along u x) (hx : x ≠ 0) : Along x u := by
  obtain ⟨r,rfl⟩ := h
  have hr : r ≠ 0 := fun t => hx (by simp [t])
  exact ⟨r⁻¹,(inv_smul_smul₀ hr u).symm⟩

theorem Along.trans (h : Along u x) (k : Along x y) : Along u y := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨b*a,(mul_smul b a u).symm⟩

theorem Along.neg (h : Along u x) : Along u (-x) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨-a,by simp⟩

theorem Along.add (h : Along u x) (k : Along u y) : Along u (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a+b,(add_smul a b u).symm⟩

theorem Along.sub (h : Along u x) (k : Along u y) : Along u (x-y) :=
  by rw [sub_eq_add_neg]; exact h.add k.neg

theorem Along.kill (h : Along u x) {f : Form E} (hu : f u = 0) : f x = 0 := by
  obtain ⟨r,rfl⟩ := h
  simp [hu]

end Brass
