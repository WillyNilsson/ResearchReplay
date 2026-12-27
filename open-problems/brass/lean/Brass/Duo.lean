import Brass.Inner
import Brass.Height

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Duo (A B : Rail E) : Prop where
  dir : A.u = B.u
  hit : A.Hits B.o

structure Layers (A B C D : Rail E) : Prop where
  low : Duo A B
  high : Duo C D
  height : ∃ f : Form E, Short f ∧ f A.u = 0 ∧ f C.u = 0 ∧
    f B.o = f A.o ∧ f D.o = f C.o ∧ f C.o - f A.o = 1

structure Opposite (A B C D : Rail E) : Prop where
  low : Duo A B
  high : Duo C D
  parallel : A.u = C.u
  left : A.Hits C.o
  right : B.Hits C.o
  diag : Along A.u (A.o+B.o-(C.o+D.o))

variable {A B C D : Rail E} {x y : E}

theorem Rail.Hits.shift (h : A.Hits x) (t : ℝ) : A.Hits (x + t • A.u) := by
  show QUnit A.u (x + t • A.u - A.o)
  rw [show x+t•A.u-A.o = x-A.o + t•A.u by abel]
  exact QUnit.translate h _

theorem Duo.rev (h : Duo A B) : Duo B A := by
  refine ⟨h.dir.symm,?_⟩
  unfold Rail.Hits
  rw [← h.dir,← neg_sub]
  exact QUnit.neg h.hit

theorem Duo.free (h : Duo A B) (g : B.On x) : A.Hits x := by
  obtain ⟨r,e⟩ := g
  have t : x = B.o + r•A.u := by rw [h.dir,← e]; abel
  rw [t]
  exact h.hit.shift r

theorem Duo.unit (h : Duo A B) : QUnit A.u (B.o-A.o) := h.hit

theorem Duo.common (h : Duo A B) (ax : A.Hits x) (bx : B.Hits x) :
    Common A.u (B.o-A.o) (x-A.o) := by
  refine ⟨ax,?_⟩
  rw [show x-A.o-(B.o-A.o) = x-B.o by abel, h.dir]
  exact bx

theorem Duo.hit_side (h : Duo A B) {f : Form E}
    (hu : f A.u = 0) (hb : f B.o = f A.o) (g : A.Hits x) (k : B.Hits x)
    (hy : f x - f A.o = 1) (dim : finrank ℝ E = 3)
    (t : A.Hits y) (r : B.Hits y) :
    f y - f A.o = 1 ∨ f y - f A.o = -1 := by
  have e := (h.common g k).heights dim A.nz h.unit (h.common t r)
    hu (by simp [hb]) (by simpa using hy)
  simpa using e

theorem Layers.flipAB (h : Layers A B C D) : Layers B A C D := by
  obtain ⟨f,hf,hu,hv,hl,hr,he⟩ := h.height
  exact ⟨h.low.rev,h.high,⟨f,hf,h.low.dir ▸ hu,hv,hl.symm,hr,by linarith⟩⟩

theorem Layers.flipCD (h : Layers A B C D) : Layers A B D C := by
  obtain ⟨f,hf,hu,hv,hl,hr,he⟩ := h.height
  exact ⟨h.low,h.high.rev,⟨f,hf,hu,h.high.dir ▸ hv,hl,hr.symm,by linarith⟩⟩

theorem Layers.swap (h : Layers A B C D) : Layers C D A B := by
  obtain ⟨f,hf,hu,hv,hl,hr,he⟩ := h.height
  exact ⟨h.high,h.low,⟨-f,hf.neg,by simp [hv],by simp [hu],
    by simp [hr],by simp [hl],by simp only [LinearMap.neg_apply]; linarith⟩⟩

theorem Layers.upper_out (h : Layers A B C D) (xC : C.On x) :
    A.Hits x ∨ 1 ≤ ‖x-A.o‖ := by
  obtain ⟨f,hf,hu,hv,hl,hr,he⟩ := h.height
  right
  apply le_trans _ (hf _)
  rw [map_sub,xC.const hv,he]

theorem Duo.go (h : Duo A B) (t : A.On x) (r : B.On y) :
    1 ≤ ‖x-y‖ := (h.rev.free t).ge r

theorem Layers.ge (h : Layers A B C D) (t : A.On x) (r : C.On y) : 1 ≤ ‖x-y‖ := by
  obtain ⟨f,hf,hu,hv,hl,hr,he⟩ := h.height
  rw [norm_sub_rev]
  apply le_trans _ (hf _)
  rw [map_sub,r.const hv,t.const hu,he]

end Brass
