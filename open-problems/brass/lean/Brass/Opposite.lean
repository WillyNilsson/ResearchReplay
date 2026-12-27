import Brass.Duo

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {A B C D : Rail E} {x y u : E}

theorem QUnit.slide (h : QUnit u x) (t : Along u (y-x)) : QUnit u y := by
  obtain ⟨r,e⟩ := t
  rw [show y = x + r • u by rw [← e]; abel]
  exact h.translate _

theorem Opposite.flipAB (h : Opposite A B C D) : Opposite B A C D := by
  refine ⟨h.low.rev,h.high,h.low.dir.symm.trans h.parallel,h.right,h.left,?_⟩
  rw [←h.low.dir,add_comm B.o A.o]
  exact h.diag

theorem Opposite.lastA (h : Opposite A B C D) : A.Hits D.o := by
  have t : QUnit A.u (B.o-C.o) := by
    rw [h.low.dir,← neg_sub]
    exact QUnit.neg h.right
  apply t.slide
  rw [show D.o-A.o-(B.o-C.o) = -(A.o+B.o-(C.o+D.o)) by abel]
  exact h.diag.neg

theorem Opposite.flipCD (h : Opposite A B C D) : Opposite A B D C := by
  refine ⟨h.low,h.high.rev,h.parallel.trans h.high.dir,h.lastA,h.flipAB.lastA,?_⟩
  rw [add_comm D.o C.o]
  exact h.diag

theorem Opposite.swap (h : Opposite A B C D) : Opposite C D A B := by
  refine ⟨h.high,h.low,h.parallel.symm,(show Duo A C from ⟨h.parallel,h.left⟩).rev.hit,
    (show Duo A D from ⟨h.flipCD.parallel,h.lastA⟩).rev.hit,?_⟩
  rw [← h.parallel]
  exact h.diag.rev

theorem Opposite.flat (h : Opposite A B C D) :
    ¬ Height A.u (B.o-A.o) (C.o-A.o) := by
  rintro ⟨f,hf,hu,hb,hc⟩
  have d := h.diag.kill hu
  have e := h.high.unit.abs_le f hf (h.parallel ▸ hu)
  simp only [map_sub,map_add] at d hb hc e
  linarith [(abs_le.mp e).1]

theorem Opposite.completeD (h : Opposite A B C D) (dim : finrank ℝ E = 3)
    (a : A.Hits x) (b : B.Hits x) (c : C.Hits x) : D.On x := by
  rcases (h.low.common h.left h.right).no_height dim A.nz h.low.unit
      (h.low.common a b) h.flat with t|t
  · rw [show x-A.o-(C.o-A.o) = x-C.o by abel,h.parallel] at t
    exact (c.off t).elim
  · unfold Rail.On
    rw [← h.high.dir,← h.parallel]
    have e : x-D.o = x-A.o-(B.o-A.o-(C.o-A.o))+(A.o+B.o-(C.o+D.o)) := by abel
    rw [e]
    exact t.add h.diag

theorem Opposite.complete (h : Opposite A B C D) (dim : finrank ℝ E = 3)
    (b : B.Hits x) (c : C.Hits x) (d : D.Hits x) : A.On x :=
  h.swap.flipCD.completeD dim c d b

end Brass
