import Brass.Base

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Four unit cross distances with short diagonals inside the classes. -/
structure Rect (x y z w : E) : Prop where
  xy : ‖x - y‖ < 1
  zw : ‖z - w‖ < 1
  xz : ‖x - z‖ = 1
  xw : ‖x - w‖ = 1
  yz : ‖y - z‖ = 1
  yw : ‖y - w‖ = 1

variable {x y z w : E}

omit [NormedSpace ℝ E] in
theorem Rect.first (h : Rect x y z w) : Rect y x z w :=
 ⟨by rw [norm_sub_rev]; exact h.xy,h.zw,h.yz,h.yw,h.xz,h.xw⟩

omit [NormedSpace ℝ E] in
theorem Rect.last (h : Rect x y z w) : Rect x y w z :=
 ⟨h.xy,by rw [norm_sub_rev]; exact h.zw,h.xw,h.xz,h.yw,h.yz⟩

theorem Rect.side (h : Rect x y z w) {a b : ℝ} (ha : a ≤ 1/2) (hb : b ≤ 1/2)
    (e : z - x = a • (y - x) + b • (z - w)) : False := by
  obtain ⟨f,hf,he⟩ := norming (z-x)
  rw [norm_sub_rev,h.xz] at he
  have hn : 0 ≤ f (y-x) := by
    have hu := hf (z-y)
    rw [norm_sub_rev,h.yz] at hu
    rw [map_sub] at hu he ⊢
    linarith
  have hm : 0 ≤ f (z-w) := by
    have hu := hf (w-x)
    rw [norm_sub_rev,h.xw] at hu
    rw [map_sub] at hu he ⊢
    linarith
  have hxy : f (y-x)<1 := (hf _).trans_lt (by rw [norm_sub_rev]; exact h.xy)
  have hzw := (hf _).trans_lt h.zw
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  linarith [mul_le_mul_of_nonneg_right ha hn, mul_le_mul_of_nonneg_right hb hm]

theorem Rect.skew (h : Rect x y z w) (a b : ℝ) :
    z - x ≠ a • (y - x) + b • (z - w) := by
  intro e
  rcases le_total a (1/2) with ha|ha <;> rcases le_total b (1/2) with hb|hb
  · exact h.side ha hb e
  · apply h.last.side ha (show 1-b ≤ 1/2 by linarith)
    calc
      w-x = (z-x)-(z-w) := by abel
      _ = _ := by rw [e]; module
  · apply h.first.side (show 1-a ≤ 1/2 by linarith) hb
    calc
      z-y = (z-x)-(y-x) := by abel
      _ = _ := by rw [e]; module
  · apply h.first.last.side (show 1-a ≤ 1/2 by linarith) (show 1-b ≤ 1/2 by linarith)
    calc
      w-y = (z-x)-(y-x)-(z-w) := by abel
      _ = _ := by rw [e]; module

end Brass
