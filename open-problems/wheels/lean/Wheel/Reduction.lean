import Wheel.Modulo
import Wheel.Row1
import Wheel.Row2
import Wheel.Row3
import Wheel.Row4
import Wheel.Row5
import Wheel.Row6

namespace Wheel

theorem Template.multiple (k : ℕ) : Cover Template.Edge ((19*k+5)/6) k := by
  have H (r : ℕ) (hr : r<6) : Cover Template.Edge ((19*r+5)/6) r := by
    have hs : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Cover.zero _
    · exact Template.row1
    · exact Template.row2
    · exact Template.row3
    · exact Template.row4
    · exact Template.row5
  have h := (Template.row6.repeat (k/6)).add (H (k%6) (by omega))
  rwa [show 19*(k/6)+(19*(k%6)+5)/6=(19*k+5)/6 by omega, show 6*(k/6)+k%6=k by omega] at h

namespace Short
open Template
variable {V : Type*} {C : Config V} {n : ℕ} (R : Short C n)

def Role (f : V → Bit) (x : V) (w : Node) : Prop :=
  (∃ i : Fin n, R.pos i=x ∧ w=Sum.inl (fivePos i)) ∨
  (∃ j : Fin 11, R.ring.out x ∧ w=Sum.inr (f x,j) ∧ ∀ i, sees j i=true ↔ R.Near x i)

theorem role (f : V → Bit) (x : V) : ∃ w : Node, R.Role f x w := by
  classical
  by_cases hx : ∃ i : Fin n, R.pos i=x
  · obtain ⟨i,hi⟩ := hx
    exact ⟨_,Or.inl ⟨i,hi,rfl⟩⟩
  · obtain ⟨u,hu⟩ := R.coded x
    exact ⟨_,Or.inr ⟨u,fun i h => hx ⟨i,h⟩,rfl,hu⟩⟩

theorem edge_role {x y : V} {u v : Node} {f : V → Bit} (e : C.E x y)
    (hf : ∀ {x y}, R.ring.out x → R.ring.out y → C.E x y → f x≠f y)
    (hx : R.Role f x u) (hy : R.Role f y v) : Edge u v := by
  rcases hx with ⟨i,rfl,rfl⟩|⟨i,hx,rfl,hi⟩ <;>
    rcases hy with ⟨j,rfl,rfl⟩|⟨j,hy,rfl,hj⟩
  · exact R.chord e
  · exact (hj _).2 ⟨i,rfl,C.symm e⟩
  · exact (hi _).2 ⟨j,rfl,e⟩
  · refine ⟨hf hx hy e,?_⟩
    intro a ha hb
    exact R.compatible e ((hi a).1 ha) ((hj a).1 hb)

include R in
theorem multiple [Fintype V] (k : ℕ) : Cover C.E ((19*k+5)/6) k := by
  obtain ⟨f,hf⟩ := R.ring.exterior
  choose F hF using R.role f
  exact (Template.multiple k).pull F (fun e => R.edge_role e hf (hF _) (hF _))

end Short

namespace Config
variable {V : Type*} [Fintype V] (C : Config V)

theorem triangle_free (h : ¬Nonempty (Tri C)) (k : ℕ) :
    Cover C.E ((19*k+5)/6) k := by
  rcases Short.exists_or C h with hs|⟨n,⟨R⟩⟩
  · have H := hs.cover.repeat k
    rw [one_mul] at H
    exact H.weaken (by omega)
  · exact R.multiple k

end Config

end Wheel

