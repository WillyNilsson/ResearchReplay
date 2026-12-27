import Brass.Class

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Parts (E : Type*) := Idx → Finset E

structure Blocks (s : Finset E) (m : ℕ) (p : Parts E) : Prop where
  sub : ∀ i, p i ⊆ s
  size : ∀ i, #(p i) = m
  edge : ∀ i j, i ≠ j → Across (p i) (p j)

structure Batch (s : Finset E) (m : ℕ) (p : Parts E) : Prop extends Blocks s m p where
  close : ∀ i, Close (p i)

structure Core (s : Finset E) (m : ℕ) (L : Frame E) (p : Parts E) : Prop where
  sub : ∀ i, p i ⊆ s
  size : ∀ i, #(p i) = m
  ready : ∀ i x, x ∈ p i → Ready L i x
  solid : Solid L

variable {s : Finset E} {m : ℕ} {p : Parts E} {L : Frame E}

theorem order_pair {i j : Idx} (ne : i ≠ j) :
    ∃ e : Equiv.Perm Idx, e 0 = i ∧ e 1 = j := by
  let a := Equiv.swap 0 i
  have t : a 0 = i := Equiv.swap_apply_left _ _
  have g : i ≠ a 1 := t ▸ a.injective.ne (by decide : (0:Idx) ≠ 1)
  exact ⟨a.trans (Equiv.swap (a 1) j),
    by simp only [Equiv.trans_apply,t]; exact Equiv.swap_apply_of_ne_of_ne g ne,
    Equiv.swap_apply_left _ _⟩

omit [NormedSpace ℝ E] in
theorem Batch.permute (h : Batch s m p) (e : Equiv.Perm Idx) : Batch s m (p ∘ e) where
  sub i := h.sub (e i)
  size i := h.size (e i)
  edge i j ne := h.edge (e i) (e j) (e.injective.ne ne)
  close i := h.close (e i)

theorem Batch.core (h : Batch s m p) (dim : finrank ℝ E = 3)
    (seed : ∀ i, Seed (p i) (L i)) (style : Style L) : Core s m L p := by
  have every : ∀ i x, x ∈ p i → ∀ j, i ≠ j → (L j).Hits x :=
    fun i x hx j ne => (seed j).hit (h.edge i j ne _ hx)
  have so := style.solid dim (fun i j ne => every i _ (seed i).mem j ne)
  refine ⟨h.sub,h.size,?_,so⟩
  intro i x hx
  apply so.fill
  intro j ne
  obtain ⟨t,c,sub,g⟩ := (seed j).rep
  exact ⟨t,c,fun z hz => ⟨⟨g z hz,every j z (sub hz)⟩,h.edge i j ne x hx z (sub hz)⟩⟩

end Brass
