import Brass.Base
import Brass.Widths

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Rim (u : E) (f h : Form E) where
  x : E
  y : E
  x1 : ‖x‖ = 1
  y1 : ‖y‖ = 1
  top : f x = 1
  bot : f y = 1
  hx : h x = 0
  hy : h y = 0
  long : ∃ t : ℝ, 1 < t ∧ x-y = t • u

variable {u v x y : E} {f g h : Form E}

/-- Along an axis with unit direction the absolute change of a linear form
is the length times the absolute value on that direction. -/
theorem Along.slope (k : Along u x) (hu : ‖u‖=1) (g : Form E) :
    |g x| = |g u| * ‖x‖ := by
  obtain ⟨t,rfl⟩ := k
  rw [map_smul,smul_eq_mul,abs_mul,norm_smul,hu,Real.norm_eq_abs]
  ring

theorem Rim.width (p : Rim u f h) (g : Form E) (ng : g u ≠ 0) :
    |g u| < |g p.x - g p.y| := by
  obtain ⟨t,ht,he⟩ := p.long
  have pos : 0 < t := by linarith
  rw [← map_sub,he,map_smul,smul_eq_mul,abs_mul,abs_of_pos pos]
  exact lt_mul_of_one_lt_left (abs_pos.mpr ng) ht

theorem Rim.self_bound (p : Rim u f h) (v1 : ‖v‖=1)
    (ker : ∀ z, h z = 0 → g z = 0 → Along v z) :
    |g p.x-g p.y| ≤ |f v| * (|g p.x|+|g p.y|) := by
  let z := g p.x • p.y - g p.y • p.x
  have kz := ker z (by simp [z,p.hy,p.hx])
    (by simp [z]; ring)
  have fz : f z = g p.x - g p.y := by simp [z,p.top,p.bot]
  have nz : ‖z‖ ≤ |g p.x| + |g p.y| := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_smul,norm_smul,p.x1,p.y1,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one]
  rw [← fz,kz.slope v1]
  exact mul_le_mul_of_nonneg_left nz (abs_nonneg _)

theorem cross_bound (hu : ‖u‖ = 1) (nx : ‖x‖=1) (ny : ‖y‖=1)
    (fx : f x = 1) (gy : g y = 1) (hx : h x = 0) (hy : h y = 0)
    (ker : ∀ z, h z = 0 → f z = 0 → Along u z) :
    1-g x*f y ≤ |g u| * (1+|f y|) := by
  let z := y - f y • x
  have kz := ker z (by simp [z,hx,hy]) (by simp [z,fx])
  have nz : ‖z‖ ≤ 1 + |f y| := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_smul,ny,nx,Real.norm_eq_abs,mul_one]
  calc
    _ = g z := by simp [z,gy,mul_comm]
    _ ≤ |g z| := le_abs_self _
    _ = _ := kz.slope hu _
    _ ≤ _ := mul_le_mul_of_nonneg_left nz (abs_nonneg _)

theorem Rim.aux (p : Rim u f h) {t : ℝ} (ht : t = g p.x ∨ t = g p.y) :
    ∃ z, t = g z ∧ ‖z‖ = 1 ∧ f z = 1 ∧ h z = 0 := by
  rcases ht with e|e
  · exact ⟨p.x,e,p.x1,p.top,p.hx⟩
  · exact ⟨p.y,e,p.y1,p.bot,p.hy⟩

theorem Rim.both (p : Rim u f h) (q : Rim v g h)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (hf : Short f) (hg : Short g)
    (gu : g u ≠ 0) (fv : f v ≠ 0)
    (kf : ∀ z, h z = 0 → f z = 0 → Along u z)
    (kg : ∀ z, h z = 0 → g z = 0 → Along v z) : 1 ≤ |g u| := by
  refine widths (abs_nonneg _) (abs_nonneg _)
    ((hg.abs_le _).trans_eq p.x1) ((hg.abs_le _).trans_eq p.y1)
    ((hf.abs_le _).trans_eq q.x1) ((hf.abs_le _).trans_eq q.y1)
    (p.width _ gu) (q.width _ fv) (p.self_bound nv kg) (q.self_bound nu kf) ?_
  intro i j hi hj
  obtain ⟨x,rfl,nx,fx,hx⟩ := p.aux hi
  obtain ⟨y,rfl,ny,gy,hy⟩ := q.aux hj
  exact ⟨cross_bound nu nx ny fx gy hx hy kf,
    by rw [mul_comm (g x) (f y)]; exact cross_bound nv ny nx gy fx hy hx kg⟩

end Brass
