import Brass.Base
import Brass.Basis

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Peel (s : Finset E) (p : E → E) where
  u : E
  f : Form E
  short : Short f
  unit : ‖u‖ ≤ 1
  coord : u ≠ 0 → f u = 1
  axis : ∃ x ∈ s, ∃ r : ℝ, u = r • p x
  done : u = 0 → ∀ x ∈ s, p x = 0

variable {s : Finset E} {p : E → E}

theorem peel_of (p : E → E) (h : s.Nonempty) : Nonempty (Peel s p) := by
  obtain ⟨a,ha,max⟩ := s.exists_max_image (fun x => ‖p x‖) h
  obtain ⟨f,g,e⟩ := norming (p a)
  refine ⟨⟨‖p a‖⁻¹ • p a, f, g, ?_, ?_, ⟨a,ha,_,rfl⟩, ?_⟩⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases q : ‖p a‖ = 0
    · simp [q]
    · exact (inv_mul_cancel₀ q).le
  · intro hn
    rw [map_smul,smul_eq_mul,e]
    exact inv_mul_cancel₀ (fun q => hn (by simp [q]))
  intro h0 x hx
  have z : p a = 0 := by
    by_contra n
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr n)) n h0
  have k := max x hx
  simp [z] at k
  exact k

namespace Peel

def left (P : Peel s p) (x : E) := p x - P.f (p x) • P.u
def val (P : Peel s p) (x : E) := P.f (p x)

theorem spent (P : Peel s p) (x : E) : ‖P.val x • P.u‖ ≤ ‖p x‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) P.unit).trans (P.short.abs_le _)

theorem residual (P : Peel s p) (x : E) : ‖P.left x‖ ≤ 2*‖p x‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (P.spent x))

theorem vanish (P : Peel s p) : ∀ x ∈ s, P.f (P.left x) = 0 := by
  intro x hx
  by_cases z : P.u = 0
  · simp [left,P.done z _ hx]
  simp [left,P.coord z]

theorem keep (P : Peel s p) {g : Form E} (h : ∀ x ∈ s, g (p x) = 0) : g P.u = 0 := by
  obtain ⟨x,hx,c,e⟩ := P.axis
  simp [e,h x hx]

theorem inherit_form (P : Peel s p) {g : Form E} (h : ∀ x ∈ s, g (p x) = 0) :
    ∀ x ∈ s, g (P.left x) = 0 := by
  intro x hx
  simp [left,h x hx,P.keep h]

theorem if_done (P : Peel s p) {x : E} (h : p x = 0) : P.left x = 0 := by
  simp [left,h]

theorem all (P : Peel s p) (Q : Peel s P.left) (R : Peel s Q.left)
    (dim : finrank ℝ E = 3) (x : E) (hx : x ∈ s) : R.left x = 0 := by
  by_cases a : P.u = 0
  · exact R.if_done (Q.if_done (P.if_done (P.done a x hx)))
  by_cases b : Q.u = 0
  · exact R.if_done (Q.if_done (Q.done b x hx))
  by_cases c : R.u = 0
  · exact R.if_done (R.done c x hx)
  have f1 := P.coord a
  have f2 := Q.keep P.vanish
  have f3 := R.keep (Q.inherit_form P.vanish)
  have g2 := Q.coord b
  have g3 := R.keep Q.vanish
  have h3 := R.coord c
  have triangular : ∀ i j k : ℝ,
      P.f (i • P.u + j • Q.u + k • R.u) = 0 →
      Q.f (i • P.u + j • Q.u + k • R.u) = 0 →
      R.f (i • P.u + j • Q.u + k • R.u) = 0 → i=0 ∧ j=0 ∧ k=0 := by
    intro i j k hi hj hk
    simp [f1,f2,f3] at hi
    simp [hi,g2,g3] at hj
    simp [hi,hj,h3] at hk
    exact ⟨hi,hj,hk⟩
  have tri : Tri P.u Q.u R.u := by
    intro i j k eq
    exact triangular i j k (by simp [eq]) (by simp [eq]) (by simp [eq])
  obtain ⟨i,j,k,e⟩ := tri.span dim (R.left x)
  obtain ⟨ui,vj,wk⟩ := triangular i j k
    (e ▸ R.inherit_form (Q.inherit_form P.vanish) x hx)
    (e ▸ R.inherit_form Q.vanish x hx)
    (e ▸ R.vanish x hx)
  simp [e,ui,vj,wk]

theorem cost (P : Peel s p) (x y : E) :
    ‖p x - p y‖ ≤ ‖P.left x - P.left y‖ + |P.val x - P.val y| := by
  calc
    ‖p x - p y‖ = ‖(P.left x - P.left y) + (P.val x-P.val y) • P.u‖ := by
      congr 1
      unfold left val
      module
    _ ≤ _ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) P.unit
end Peel

end Brass
