import Brass.Base
import Brass.Basis
import Brass.Skew

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {u v w x y z : E}

theorem tri_of_independent (hu : u ≠ 0) (hv : ¬ Along u v)
    (hw : ∀ a b : ℝ, w ≠ a • u + b • v) : Tri u v w := by
  intro a b c e
  have hc : c = 0 := by
    by_contra hn
    have t : c • w = -(a • u + b • v) := by
      exact eq_neg_of_add_eq_zero_right e
    apply hw (-(c⁻¹*a)) (-(c⁻¹*b))
    calc
      w = c⁻¹ • (c • w) := (inv_smul_smul₀ hn w).symm
      _ = _ := by rw [t]; module
  rw [hc,zero_smul,add_zero] at e
  have hb : b = 0 := by
    by_contra hn
    apply hv
    refine ⟨-(b⁻¹*a),?_⟩
    calc
      v = b⁻¹ • (b • v) := (inv_smul_smul₀ hn v).symm
      _ = _ := by rw [eq_neg_of_add_eq_zero_right e]; module
  rw [hb,zero_smul,add_zero] at e
  exact ⟨(smul_eq_zero.mp e).resolve_right hu,hb,hc⟩

theorem Rect.tri (h : Rect x y z w) (hxy : x ≠ y) (hn : ¬ Along (y-x) (w-z)) :
    Tri (y-x) (w-z) (z-x) := by
  apply tri_of_independent (sub_ne_zero.mpr hxy.symm) hn
  intro a b t
  apply h.skew a (-b)
  rw [t]
  module

theorem Rect.samePlane (h : Rect x y z w) (dim : finrank ℝ E = 3)
    {f : Form E} (fn : f ≠ 0) (hy : f y = f x) (hz : f z = f x) (hw : f w = f x)
    (hxy : x ≠ y) : Along (y-x) (w-z) := by
  by_contra hn
  exact fn ((h.tri hxy hn).zero_form dim (by simp [hy]) (by simp [hw,hz]) (by simp [hz]))

theorem QUnit.notAlong (h : QUnit u x) : ¬ Along u x := by
  obtain ⟨f,_,hu,hx⟩ := h.eq
  intro e
  linarith [e.kill hu]

theorem Along.smul (h : Along u x) (r : ℝ) : Along u (r • x) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨r*a,(mul_smul r a u).symm⟩

theorem Along.rev (h : Along u (x-y)) : Along u (y-x) := by
  simpa only [neg_sub] using h.neg

theorem Along.swap {w : E} (h : Along (x-y) w) : Along (y-x) w := by
  exact (show Along (y-x) (x-y) from (along_self (y-x)).rev).trans h

end Brass
