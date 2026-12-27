import Wheel.Short
import Wheel.Template

namespace Wheel.Short
open Template

/-- A walk around C5 followed by cancelling pairs of steps. -/
def fivePos (i : ℕ) : Fin 5 :=
  ⟨if i<5 then i else (i-5)%2, by split <;> omega⟩

variable {V : Type*} {C : Config V} {n : ℕ} (R : Short C n)

theorem chord {i j : Fin n} (e : C.E (R.pos i) (R.pos j)) :
    Adj (fivePos i) (fivePos j) := by
  have H := R.odd
  have H' := R.five
  rcases Nat.le_total i.val j.val with h|h
  · have g := R.gaps h (Walk.one e)
    simp only [Adj,fivePos]
    split_ifs <;> omega
  · have g := R.gaps h (Walk.one (C.symm e))
    simp only [Adj,fivePos]
    split_ifs <;> omega

theorem two {i j : Fin n} (e : Walk C (R.pos i) (R.pos j) 2) :
    ¬Adj (fivePos i) (fivePos j) := by
  have H := R.odd
  have H' := R.five
  rcases Nat.le_total i.val j.val with h|h
  · have g := R.gaps h e
    simp only [Adj,fivePos]
    split_ifs <;> omega
  · have g := R.gaps h e.rev
    simp only [Adj,fivePos]
    split_ifs <;> omega

theorem three {i j : Fin n} (e : Walk C (R.pos i) (R.pos j) 3) :
    fivePos i ≠ fivePos j := by
  have H := R.odd
  have H' := R.five
  rcases Nat.le_total i.val j.val with h|h
  · have g := R.gaps h e
    simp only [ne_eq,Fin.ext_iff,fivePos]
    split_ifs <;> omega
  · have g := R.gaps h e.rev
    simp only [ne_eq,Fin.ext_iff,fivePos]
    split_ifs <;> omega

def Near (x : V) (a : Fin 5) := ∃ i : Fin n, fivePos i=a ∧ C.E x (R.pos i)

theorem compatible {x y : V} {a : Fin 5} (he : C.E x y) (hx : R.Near x a)
    (hy : R.Near y a) : False := by
  obtain ⟨i,hi,ex⟩ := hx
  obtain ⟨j,hj,ey⟩ := hy
  exact R.three (((Walk.one (C.symm ex)).add (Walk.one he)).add
    (Walk.one ey)) (hi.trans hj.symm)

theorem coded (x : V) : ∃ u : Fin 11, ∀ i, sees u i = true ↔ R.Near x i := by
  classical
  let f : Fin 5 → Bool := fun i => decide (R.Near x i)
  have h (i : Fin 5) : f i=true ↔ R.Near x i := by simp [f]
  have hi : Independent f := by
    intro a b ha hb
    obtain ⟨i,rfl,ex⟩ := (h a).mp ha
    obtain ⟨j,rfl,ey⟩ := (h b).mp hb
    exact R.two ((Walk.one (C.symm ex)).add (Walk.one ey))
  obtain ⟨u,hu⟩ := code f hi
  exact ⟨u,fun i => by rw [hu,h]⟩

end Wheel.Short

