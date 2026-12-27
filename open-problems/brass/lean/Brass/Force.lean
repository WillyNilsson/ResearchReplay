import Brass.Class

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {s t : Finset E} {A B C D : Rail E}

theorem Duo.forces (ab : Duo A B) (dim : finrank ℝ E = 3)
    (st : Across s t) (hs : Close s) (ht : Close t) (ns : 2 < #s) (nt : 2 < #t)
    (as' : ∀x ∈ s, A.Hits x) (bs' : ∀x ∈ s, B.Hits x)
    (at' : ∀x ∈ t, A.Hits x) (bt' : ∀x ∈ t, B.Hits x) :
    ∃ C D, Seed s C ∧ Seed t D ∧ Shape A B C D := by
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < #s by omega)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < #t by omega)
  have k := ab.common (as' _ hc) (bs' _ hc)
  by_cases hv : Height A.u (B.o-A.o) (c-A.o)
  · obtain ⟨f,hf,hu,hb,fc⟩ := hv
    have fn : f ≠ 0 := by intro e; simp [e] at fc
    have flat : ∀ z, A.Hits z → B.Hits z → ‖c-z‖ ≤ 1 → f z = f c := by
      intro z az bz le
      have t := k.same_height dim A.nz ab.unit (ab.common az bz) hf hu hb fc
        (by rwa [show c-A.o-(z-A.o) = c-z by abel])
      simp only [map_sub] at t fc
      linarith
    have xs := fun x hx => flat x (as' x hx) (bs' x hx) (hs c hc x hx).le
    have yt := fun y hy => flat y (at' y hy) (bt' y hy) (st c hc y hy).le
    obtain ⟨C,D,hC,hD,cd,u,v,w⟩ := st.planar dim hs ht ns nt fn xs yt
    refine ⟨C,D,hC,hD,Or.inr ⟨ab,cd,f,hf,hu,u,?_,?_,?_⟩⟩
    · rw [map_sub] at hb; linarith
    · exact w.trans v.symm
    · rw [map_sub] at fc; linarith
  · let C : Rail E := ⟨c,A.u,A.unit⟩
    let D : Rail E := ⟨d,A.u,A.unit⟩
    have sc : C.InSet s := by
      intro x hx
      have e := k.near dim A.nz ab.unit (ab.common (as' _ hx) (bs' _ hx)) hv
        (by rw [show c-A.o-(x-A.o) = c-x by abel]; exact hs c hc x hx)
      rw [show x-A.o-(c-A.o) = x-c by abel] at e
      exact e
    have both : ∀ y ∈ t, Along A.u (y-(A.o+B.o-c)) := by
      intro y hy
      rcases k.no_height dim A.nz ab.unit (ab.common (at' _ hy) (bt' _ hy)) hv with h|h
      · rw [show y-A.o-(c-A.o) = y-c by abel] at h
        exact ((sc.hits ns (st.rev y hy)).off h).elim
      · rwa [show y-A.o-(B.o-A.o-(c-A.o)) = y-(A.o+B.o-c) by abel] at h
    have td : D.InSet t := by
      intro y hy
      have e := (both y hy).sub (both d hd)
      rw [show y-(A.o+B.o-c)-(d-(A.o+B.o-c))=y-d by abel] at e
      exact e
    have a := sc.seed hc ns
    have b := td.seed hd nt
    refine ⟨C,D,a,b,Or.inl ⟨ab,a.duo b st rfl,rfl,as' _ hc,bs' _ hc,?_⟩⟩
    change Along A.u (A.o+B.o-(c+d))
    rw [show A.o+B.o-(c+d) = A.o+B.o-c-d by abel]
    exact (both _ hd).rev

end Brass
