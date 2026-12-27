import Brass.Length
import Brass.Opposite

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Idx := Fin 4
abbrev Frame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Idx → Rail E

structure Ready (L : Frame E) (i : Idx) (x : E) : Prop where
  on : (L i).On x
  hit : ∀ j, i ≠ j → (L j).Hits x

def Evidence (L : Frame E) (i : Idx) (z : E) :=
  ∃ s : Finset E, 2 < #s ∧ ∀ x ∈ s, Ready L i x ∧ ‖z-x‖ = 1

def Origin (L : Frame E) := ∀ i j, i ≠ j → (L j).Hits (L i).o

def Shape (A B C D : Rail E) := Opposite A B C D ∨ Layers A B C D

def Style (L : Frame E) := Shape (L 0) (L 1) (L 2) (L 3)

structure Order4 (i j k l : Idx) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l
  all : ∀ t, i ≠ t → t=j ∨ t=k ∨ t=l

def Links {L : Frame E} (a : ∀ i, Chord (L i)) :=
  ∀ i j, i ≠ j → (a i).Joined (a j)

structure Solid (L : Frame E) : Prop where
  fill : ∀ i z, (∀ j, i ≠ j → Evidence L j z) → Ready L i z
  short : ∀ a : ∀ i, Chord (L i), Links a → ∀ i, (a i).len < 2
  unique : ∀ a : ∀ i, Chord (L i), Links a → ∀ i j, i ≠ j → 1 < (a i).len → (a j).len < 1

variable {L : Frame E} {i j k l : Idx} {x y z : E}

theorem Ready.apart (h : Ready L i x) (g : Ready L j x) : i = j := by
  by_contra ne
  exact (h.hit j ne).off g.on

theorem Evidence.hit (h : Evidence L i z) : (L i).Hits z := by
  obtain ⟨s,c,t⟩ := h
  have g : (L i).InSet s := fun x hx => (t x hx).1.on
  exact g.hits c (fun x hx => (t x hx).2)

theorem Evidence.two (h : Evidence L i z) :
    ∃ x y, x ≠ y ∧ (Ready L i x ∧ ‖z-x‖=1) ∧ (Ready L i y ∧ ‖z-y‖=1) := by
  obtain ⟨s,c,t⟩ := h
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < #s by omega)
  exact ⟨x,y,ne,t x hx,t y hy⟩

theorem Style.order (h : Style L) (i : Idx) :
    ∃ j k l, Order4 i j k l ∧ Shape (L i) (L j) (L k) (L l) := by
  fin_cases i
  · exact ⟨1,2,3,by constructor <;> decide,h⟩
  · exact ⟨0,2,3,by constructor <;> decide,Or.imp Opposite.flipAB Layers.flipAB h⟩
  · exact ⟨3,0,1,by constructor <;> decide,Or.imp Opposite.swap Layers.swap h⟩
  · exact ⟨2,0,1,by constructor <;> decide,
      Or.imp (fun t => t.swap.flipAB) (fun t => t.swap.flipAB) h⟩

theorem Style.finish (h : Style L) (dim : finrank ℝ E = 3) (o : Origin L)
    (e : ∀ j, i ≠ j → Evidence L j z) : Ready L i z := by
  refine ⟨?_,fun j ne => (e j ne).hit⟩
  obtain ⟨j,k,l,p,r|r⟩ := h.order i
  · exact r.complete dim (e j p.ij).hit (e k p.ik).hit (e l p.il).hit
  apply r.complete dim (o _ _ p.ik) (o _ _ p.il) (e j p.ij).hit (e k p.ik).hit (e l p.il).hit
  obtain ⟨x,y,ne,⟨rx,hx⟩,ry,hy⟩ := (e k p.ik).two
  obtain ⟨w,_,_,⟨rw,hw⟩,_⟩ := (e l p.il).two
  exact ⟨x,y,w,ne,rx.on,rx.hit _ p.ik.symm,rx.hit _ p.kl,hx,
     ry.on,ry.hit _ p.ik.symm,hy,rw.on,rw.hit _ p.il.symm,hw⟩

theorem Style.solid (h : Style L) (dim : finrank ℝ E = 3) (o : Origin L) : Solid L := by
  refine ⟨fun _ _ => h.finish dim o,?_,?_⟩
  · intro a t i
    obtain ⟨j,k,l,p,r|r⟩ := h.order i
    · exact (t _ _ p.ij).lt r.low.dir
    · exact (t _ _ p.ij).lt r.low.dir
  · intro a t i m ne ha
    obtain ⟨j,k,l,p,r⟩ := h.order i
    have ij := t _ _ p.ij
    have ik := t _ _ p.ik
    have il := t _ _ p.il
    have kl := t _ _ p.kl
    have du : Duo (L i) (L j) := by rcases r with r|r <;> exact r.low
    rcases p.all _ ne with rfl|rfl|rfl
    · linarith [ij.le du.dir]
    · rcases r with r|r
      · linarith [ik.le r.parallel]
      exact r.limit dim ij kl ik il ha
    · rcases r with r|r
      · linarith [il.le r.flipCD.parallel]
      exact r.flipCD.limit dim ij kl.rev il ik ha

end Brass
