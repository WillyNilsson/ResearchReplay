import Brass.Common
import Brass.Triple

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A unit supporting height transverse to the lines through 0 and b. -/
def Height (u b c : E) : Prop :=
  ∃ h : Form E, Short h ∧ h u = 0 ∧ h b = 0 ∧ h c = 1

variable {u b c d : E}

theorem Common.tri (C : Common u b c) (hu : u ≠ 0) (B : QUnit u b) : Tri u b c := by
  apply tri_of_independent hu B.notAlong
  intro r t e
  exact C.not_flat B t r (e.trans (add_comm _ _))

theorem Common.height_of (C : Common u b c) (D : Common u b d)
    {t r : ℝ} (eq : d = c+t•b+r•u) (ht : t ≠ 0) : Height u b c := by
  rcases lt_or_gt_of_ne ht with hn|hp
  · obtain ⟨f,hf,hu,he⟩ := C.right.eq
    have hc := C.left.le f hf hu
    have hd := D.right.le f hf hu
    rw [map_sub] at he hd
    simp [eq,hu] at hd
    have hn' : 0 ≤ f b := by
      by_contra! h
      linarith [mul_pos_of_neg_of_neg hn h]
    exact ⟨f,hf,hu,by linarith,by linarith⟩
  · obtain ⟨f,hf,hu,he⟩ := C.left.eq
    have hc := C.right.le f hf hu
    have hd := D.left.le f hf hu
    rw [map_sub] at hc
    simp [eq,hu] at hd
    have hn' : f b ≤ 0 := by
      by_contra! h
      linarith [mul_pos hp h]
    exact ⟨f,hf,hu,by linarith,he⟩

theorem Common.heights (dim : finrank ℝ E = 3) (hu : u ≠ 0) (B : QUnit u b)
    (C : Common u b c) (D : Common u b d) {f : Form E}
    (fu : f u = 0) (fb : f b = 0) (fc : f c = 1) : f d = 1 ∨ f d = -1 := by
  obtain ⟨r,t,a,he⟩ := (C.tri hu B).span dim d
  have e : d = a • c + t • b + r • u := by rw [he]; module
  simpa [he,fu,fb,fc] using (show f d = 1 ∨ f d = -1 by
    simpa [he,fu,fb,fc] using C.ratio D B e)

theorem Common.same_height (dim : finrank ℝ E = 3) (hu : u ≠ 0) (B : QUnit u b)
    (C : Common u b c) (D : Common u b d) {f : Form E}
    (hf : Short f) (fu : f u = 0) (fb : f b = 0) (fc : f c = 1)
    (le : ‖c-d‖ ≤ 1) : f d = 1 := by
  have h := (hf _).trans le
  rw [map_sub] at h
  exact (C.heights dim hu B D fu fb fc).resolve_right (by intro; linarith)

theorem Common.no_height (dim : finrank ℝ E = 3) (hu : u ≠ 0) (B : QUnit u b)
    (C : Common u b c) (D : Common u b d) (hn : ¬ Height u b c) :
    Along u (d-c) ∨ Along u (d-(b-c)) := by
  obtain ⟨r,t,a,he⟩ := (C.tri hu B).span dim d
  have e : d = a • c + t • b + r • u := by rw [he]; module
  rcases C.ratio D B e with h|h
  · have et : t = 0 := by
      by_contra ht
      exact hn (C.height_of D (r:=r) (by simpa [h] using e) ht)
    exact .inl ⟨r,by rw [he,h,et]; module⟩
  · have et : 1-t = 0 := by
      by_contra ht
      apply hn
      apply C.height_of D.flip (r:=-r) _ ht
      rw [he,h]
      module
    have t1 : t = 1 := by linarith
    exact .inr ⟨r,by rw [he,h,t1]; module⟩

theorem Common.far (B : QUnit u b) (C : Common u b c)
    (e : Along u (d-(b-c))) : 1 ≤ ‖c-d‖ := by
  obtain ⟨f,hf,fu,fc⟩ := C.left.eq
  have t := e.kill fu
  rw [map_sub,map_sub] at t
  apply le_trans _ (hf _)
  rw [map_sub]
  linarith [B.le f hf fu]

theorem Common.near (dim : finrank ℝ E = 3) (hu : u ≠ 0) (B : QUnit u b)
    (C : Common u b c) (D : Common u b d) (hn : ¬ Height u b c)
    (le : ‖c-d‖ < 1) : Along u (d-c) :=
  (C.no_height dim hu B D hn).resolve_right (fun k => le.not_ge (C.far B k))

end Brass
