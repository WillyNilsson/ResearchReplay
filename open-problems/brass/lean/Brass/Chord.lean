import Brass.Duo

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Chord (L : Rail E) where
  p : E
  q : E
  hp : L.On p
  hq : L.On q
  inc : L.ix p < L.ix q

variable {A B C D : Rail E} {x y : E}

namespace Chord

def len (a : Chord A) := A.ix a.q - A.ix a.p
def Ends (a : Chord A) (z : E) := z=a.p ∨ z=a.q
def In (a : Chord A) (s : Finset E) := a.p ∈ s ∧ a.q ∈ s

theorem pos (a : Chord A) : 0 < a.len := sub_pos.mpr a.inc

theorem diff (a : Chord A) : a.q-a.p = a.len • A.u := a.hq.sub a.hp

theorem norm (a : Chord A) : ‖a.q-a.p‖ = a.len := by
  rw [a.diff,norm_smul,A.unit,Real.norm_eq_abs,abs_of_pos a.pos,mul_one]

theorem norm' (a : Chord A) : ‖a.p-a.q‖ = a.len := by
  rw [norm_sub_rev,a.norm]

theorem create (hx : A.On x) (hy : A.On y) (ne : x ≠ y) :
    ∃ a : Chord A, a.len = ‖x-y‖ ∧ ∀ z, a.Ends z → z=x ∨ z=y := by
  rcases lt_or_gt_of_ne (hx.ne_ix hy ne) with h|h
  · let a : Chord A := ⟨x,y,hx,hy,h⟩
    exact ⟨a,a.norm'.symm,fun _ e => e⟩
  · let a : Chord A := ⟨y,x,hy,hx,h⟩
    exact ⟨a,a.norm.symm,fun _ e => e.symm⟩

theorem Ends.on {a : Chord A} (hz : a.Ends x) : A.On x := by
  rcases hz with rfl|rfl
  · exact a.hp
  · exact a.hq

theorem Ends.mem {a : Chord A} (hz : a.Ends x) {s : Finset E} (hs : a.In s) : x ∈ s := by
  rcases hz with rfl|rfl
  · exact hs.1
  · exact hs.2

@[simp] theorem first (a : Chord A) : a.Ends a.p := .inl rfl
@[simp] theorem last (a : Chord A) : a.Ends a.q := .inr rfl

def Joined (a : Chord A) (b : Chord B) := ∀ x y, a.Ends x → b.Ends y → ‖x-y‖ = 1

theorem Joined.rev {a : Chord A} {b : Chord B} (h : a.Joined b) : b.Joined a := by
  intro x y hx hy
  rw [norm_sub_rev]
  exact h y x hy hx

theorem ends {a : Chord A} {b : Chord B} (h : A.u = B.u) :
    (a.q-b.p)-(a.p-b.q) = (a.len+b.len) • A.u := by
  rw [add_smul,←a.diff,h,←b.diff]
  abel

theorem Joined.le {a : Chord A} {b : Chord B} (h : a.Joined b) (e : A.u = B.u) :
    a.len+b.len ≤ 2 := by
  have t := norm_sub_le (a.q-b.p) (a.p-b.q)
  rw [ends e,norm_smul,A.unit,Real.norm_eq_abs,abs_of_pos (add_pos a.pos b.pos),mul_one,
      h _ _ a.last b.first,h _ _ a.first b.last] at t
  linarith

theorem Joined.lt {a : Chord A} {b : Chord B} (h : a.Joined b) (e : A.u = B.u) :
    a.len < 2 := by linarith [h.le e,b.pos]

theorem Joined.par {a : Chord A} {b : Chord B} (h : a.Joined b) (e : Along A.u B.u) :
    a.len+b.len ≤ 2 := by
  obtain ⟨r,er⟩ := e
  have hr := B.unit
  rw [er,norm_smul,A.unit,Real.norm_eq_abs,mul_one] at hr
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hr with h1|h1
  · exact h.le (by rw [er,h1,one_smul])
  · have t := norm_sub_le (a.q-b.q) (a.p-b.p)
    have w : (a.q-b.q)-(a.p-b.p) = (a.len+b.len) • A.u := by
      calc
        _ = (a.q-a.p)-(b.q-b.p) := by abel
        _ = _ := by rw [a.diff,b.diff,er,h1]; module
    rw [w,norm_smul,A.unit,Real.norm_eq_abs,abs_of_pos (add_pos a.pos b.pos),mul_one,
      h _ _ a.last b.last,h _ _ a.first b.first] at t
    linarith

end Chord

end Brass
