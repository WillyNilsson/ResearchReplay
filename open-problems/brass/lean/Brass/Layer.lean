import Brass.Duo

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {A B C D : Rail E} {x y z u b c : E}

theorem span_height (dim : finrank ℝ E = 3) (hu : u ≠ 0) (B : QUnit u b)
    {f : Form E} (fu : f u = 0) (fb : f b = 0) (fc : f c = 1) (fx : f x = 0) :
    ∃ t r : ℝ, x = t • b + r • u := by
  have tri : Tri u b c := by
    refine tri_of_independent hu B.notAlong ?_
    intro a b' e
    rw [e,map_add,map_smul,map_smul,fu,fb] at fc
    simp at fc
  obtain ⟨r,t,s,e⟩ := tri.span dim x
  have hs : s = 0 := by simpa [e,fu,fb,fc] using fx
  exact ⟨t,r,by rw [e,hs]; module⟩

theorem kernel_along (dim : finrank ℝ E = 3) (hu : u ≠ 0) (B : QUnit u b)
    {f g : Form E} (fu : f u = 0) (fb : f b = 0) (fc : f c = 1)
    (gu : g u = 0) (gb : g b = 1) (fx : f x = 0) (gx : g x = 0) : Along u x := by
  obtain ⟨t,r,e⟩ := span_height dim hu B fu fb fc fx
  have ht : t = 0 := by simpa [e,gu,gb] using gx
  exact ⟨r,by simp [e,ht]⟩

theorem Rail.On.transfer (h : A.On y) (k : Along A.u (x-y)) : A.On x := by
  unfold Rail.On at *
  rw [show x-A.o = x-y + (y-A.o) by abel]
  exact k.add h

theorem Layers.complete (h : Layers A B C D) (dim : finrank ℝ E = 3)
    (ac : C.Hits A.o) (ad : D.Hits A.o)
    (zb : B.Hits z) (zc : C.Hits z) (zd : D.Hits z)
    (help : ∃ x y w, x ≠ y ∧
        C.On x ∧ A.Hits x ∧ D.Hits x ∧ ‖z-x‖ = 1 ∧
        C.On y ∧ A.Hits y ∧ ‖z-y‖ = 1 ∧
        D.On w ∧ A.Hits w ∧ ‖z-w‖ = 1) : A.On z := by
  obtain ⟨f,hf,fu,fv,fl,fr,fc⟩ := h.height
  have fz : f z = f A.o := by
    have e := h.high.hit_side (f:=-f) (by simp [fv]) (by simp [fr]) ac ad
      (by simp only [LinearMap.neg_apply]; linarith) dim zc zd
    have t := QUnit.le zb f hf (h.low.dir ▸ fu)
    rw [map_sub] at t
    simp only [LinearMap.neg_apply] at e
    rcases e with e|e <;> linarith
  have off : f (C.o - A.o) = 1 := by rwa [map_sub]
  have base : f (B.o-A.o) = 0 := by simp [fl]
  obtain ⟨t,r,e⟩ := span_height dim A.nz h.low.unit fu base off
    (show f (z-B.o)=0 by simp [fz,fl])
  have qu : QUnit A.u (t • (B.o-A.o) + r • A.u) := by
    rw [← e,h.low.dir]
    exact zb
  rcases h.low.unit.lineCoeff qu with et|et
  · obtain ⟨g,hg,gu,gb⟩ := h.low.unit.eq
    have gz : g z - g A.o = 2 := by
      have t := congrArg g e
      simp only [map_sub,map_add,map_smul,smul_eq_mul,et,gu] at t
      rw [map_sub] at gb
      linarith
    have pin : ∀ p : E, A.Hits p → ‖z-p‖=1 → g p - g A.o = 1 := by
      intro p hp le
      have a := QUnit.le hp g hg gu
      have b := (hg _).trans_eq le
      rw [map_sub] at a b
      linarith
    obtain ⟨x,y,w,ne,xC,xA,xD,zx,yC,yA,zy,wD,wA,zw⟩ := help
    have e1 : Along A.u (x-y) :=
      kernel_along dim A.nz h.low.unit fu base off gu gb
        (by simp [xC.const fv,yC.const fv]) (by rw [map_sub]; linarith [pin x xA zx,pin y yA zy])
    have e2 : Along A.u (x-w) :=
      kernel_along dim A.nz h.low.unit fu base off gu gb
        (by simp [xC.const fv,wD.const (h.high.dir ▸ fv),fr])
        (by rw [map_sub]; linarith [pin x xA zx,pin w wA zw])
    have par : Along C.u A.u := (xC.along yC).trans (e1.symm (sub_ne_zero.mpr ne))
    apply False.elim
    apply xD.off
    apply wD.transfer
    rw [← h.high.dir]
    exact par.trans e2
  · exact ⟨r,by
      calc
        z-A.o = (z-B.o)+(B.o-A.o) := by abel
        _ = _ := by rw [e,et]; module⟩

end Brass
