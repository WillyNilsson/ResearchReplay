import Brass.Batch
import Brass.Force

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Paired (p : Parts E) : Prop :=
  ∃ (i j : Idx) (A B : Rail E), i ≠ j ∧ A.u = B.u ∧ Seed (p i) A ∧ Seed (p j) B

variable {s : Finset E} {m : ℕ} {p : Parts E} {L : Frame E}

theorem Batch.core_of_paired (h : Batch s m p) (dim : finrank ℝ E = 3)
    (pair : Paired p) (big : 2 < m) : ∃ L q, Core s m L q := by
  obtain ⟨i,j,A,B,diff,e,si,sj⟩ := pair
  obtain ⟨r,h0,h1⟩ := order_pair diff
  let q := p ∘ r
  have g : Batch s m q := h.permute r
  have a : Seed (q 0) A := by simpa [q,h0] using si
  have b : Seed (q 1) B := by simpa [q,h1] using sj
  have t := a.duo b (g.edge 0 1 (by decide)) e
  obtain ⟨C,D,c,d,sty⟩ := t.forces dim (g.edge 2 3 (by decide)) (g.close _) (g.close _)
    (by rw [g.size]; exact big) (by rw [g.size]; exact big)
    (fun x hx => a.hit (g.edge 2 0 (by decide) x hx))
    (fun x hx => b.hit (g.edge 2 1 (by decide) x hx))
    (fun x hx => a.hit (g.edge 3 0 (by decide) x hx))
    (fun x hx => b.hit (g.edge 3 1 (by decide) x hx))
  let R : Frame E := ![A,B,C,D]
  refine ⟨R,q,g.core dim ?_ sty⟩
  intro l
  fin_cases l
  · exact a
  · exact b
  · exact c
  · exact d

end Brass
