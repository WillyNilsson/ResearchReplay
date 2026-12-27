import Brass.Triple

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Rail (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  o : E
  u : E
  unit : ‖u‖ = 1

variable {x y z u : E}

def normalize (u : E) := ‖u‖⁻¹ • u
theorem normalize_unit (hu : u ≠ 0) : ‖normalize u‖ = 1 := by
  simp [normalize,norm_smul,hu]

def through (x y : E) (ne : y ≠ x) : Rail E :=
  ⟨x,normalize (y-x),normalize_unit (sub_ne_zero.mpr ne)⟩

namespace Rail
variable {L : Rail E}

def pt (L : Rail E) (t : ℝ) : E := L.o + t • L.u

def ix (L : Rail E) (x : E) : ℝ := (norming L.u).choose (x - L.o)

def On (L : Rail E) (x : E) : Prop := Along L.u (x - L.o)

def Hits (L : Rail E) (x : E) : Prop := QUnit L.u (x - L.o)

theorem nz (L : Rail E) : L.u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [L.unit]; norm_num)

@[simp] theorem on_o (L : Rail E) : L.On L.o := by simp [On]

@[simp] theorem on_pt (L : Rail E) (t : ℝ) : L.On (L.pt t) :=
  ⟨t,by simp [pt]⟩

@[simp] theorem ix_pt (L : Rail E) (t : ℝ) : L.ix (L.pt t) = t := by
  have e := (norming L.u).choose_spec.2
  simp [ix,pt]
  rw [e,L.unit,mul_one]

theorem On.pt_ix (h : L.On x) : L.pt (L.ix x) = x := by
  obtain ⟨t,ht⟩ := h
  have e : x = L.pt t := by rw [pt,← ht]; abel
  rw [e,ix_pt]

theorem On.eq_of_ix (h : L.On x) (g : L.On y) (e : L.ix x = L.ix y) : x = y := by
  exact h.pt_ix.symm.trans ((congrArg L.pt e).trans g.pt_ix)

theorem On.ne_ix (h : L.On x) (g : L.On y) (ne : x ≠ y) : L.ix x ≠ L.ix y :=
  fun e => ne (h.eq_of_ix g e)

theorem On.sub (h : L.On x) (g : L.On y) : x-y = (L.ix x - L.ix y) • L.u := by
  calc
    x-y = L.pt (L.ix x) - L.pt (L.ix y) := by rw [h.pt_ix,g.pt_ix]
    _ = _ := by unfold pt; module

theorem On.along (h : L.On x) (g : L.On y) : Along L.u (x-y) :=
  ⟨_,h.sub g⟩

theorem On.dist_eq (h : L.On x) (g : L.On y) : ‖x-y‖ = |L.ix x - L.ix y| := by
  rw [h.sub g,norm_smul,L.unit,Real.norm_eq_abs,mul_one]

theorem On.const (h : L.On x) {f : Form E} (hu : f L.u = 0) : f x = f L.o := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Along.kill h hu

theorem Hits.move (h : L.Hits x) (g : L.On y) : QUnit L.u (x-y) := by
  obtain ⟨t,e⟩ := g
  rw [show x-y = x-L.o + (-t) • L.u by rw [neg_smul,← e]; abel]
  exact QUnit.translate h _

theorem Hits.off (h : L.Hits x) : ¬ L.On x := QUnit.notAlong h

theorem Hits.ge (h : L.Hits x) (g : L.On y) : 1 ≤ ‖x-y‖ := (h.move g).ge

theorem hits_of (g : L.On y) (h : QUnit L.u (x-y)) : L.Hits x := by
  obtain ⟨t,e⟩ := g
  unfold Hits
  rw [show x-L.o = x-y + t • L.u by rw [← e]; abel]
  exact h.translate _

theorem on_through (ne : y ≠ x) : (through x y ne).On y := by
  exact ⟨‖y-x‖,by simp [through,normalize,smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))]⟩

theorem through_iff (ne : y ≠ x) : (through x y ne).On z ↔ Along (y-x) (z-x) := by
  constructor
  · intro h
    exact (show Along (y-x) (through x y ne).u from ⟨_,rfl⟩).trans h
  · intro h
    exact Along.trans (on_through ne) h

end Rail
end Brass
