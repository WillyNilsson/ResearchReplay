import Wheel.Cover
import Wheel.Orth

namespace Wheel
variable {V : Type*}

def Tet (E : V → V → Prop) : Prop :=
  ∃ a b c d, E a b ∧ E a c ∧ E a d ∧ E b c ∧ E b d ∧ E c d

structure Tri (C : Config V) where
  t : Fin 3 → V
  complete : ∀ {i j}, i≠j → C.E (t i) (t j)

namespace Tri
variable {C : Config V} (T : Tri C)

def out (x : V) := ∀ i, T.t i≠x
def rigid (x : V) := T.out x ∧ ∃ i, ∀ j, j≠i → C.E x (T.t j)

theorem inj : Function.Injective T.t := by
  intro i j h
  by_contra he
  exact C.ne (T.complete he) h

def ring : OddRing C (Fin 3) where
  pos := T.t
  next := finRotate 3
  odd := by rw [Fintype.card_fin]; decide
  edge := fun i => T.complete ((show ∀ j, j ≠ (finRotate 3) j by decide +kernel) i)
  turn := fun i => T.inj.ne ((show ∀ j, (finRotate 3).symm j ≠ (finRotate 3) j
    by decide +kernel) i)

theorem split [Fintype V] : Split C.E T.out := T.ring.exterior

theorem not_out {x : V} (h : ¬T.out x) : ∃ i, T.t i = x := by
  unfold out at h
  push Not at h
  exact h

theorem common_unique {x y : V} (hx : ∀ i, C.E x (T.t i)) (hy : ∀ i, C.E y (T.t i)) :
    x=y := by
  by_contra h
  exact C.no_square (hx 0) (hy 0) (T.complete (show (1:Fin 3)≠0 by decide))
    (T.complete (show (2:Fin 3)≠0 by decide)) h
    (T.inj.ne (show (1:Fin 3)≠2 by decide)) (hx 1) (hx 2) (hy 1) (hy 2)

theorem missing (h : ¬ Tet C.E) (x : V) : ∃ i, ¬C.E x (T.t i) := by
  by_contra! h'
  exact h ⟨x,T.t 0,T.t 1,T.t 2,h' 0,h' 1,h' 2,T.complete (by decide),
    T.complete (by decide),T.complete (by decide)⟩

theorem rigid_disjoint (h : ¬Tet C.E) {x y : V} (e : C.E x y)
    (hx : T.rigid x) (hy : T.rigid y) : False := by
  obtain ⟨hx,i,hi⟩ := hx
  obtain ⟨hy,j,hj⟩ := hy
  by_cases hij : i=j
  · subst j
    obtain ⟨r,s,hr,hs,hrs⟩ := (show ∀ i : Fin 3, ∃ r s, r≠i ∧ s≠i ∧ r≠s by decide +kernel) i
    exact h ⟨x,y,T.t r,T.t s,e,hi r hr,hi s hs,hj r hr,hj s hs,T.complete hrs⟩
  · obtain ⟨k,hik,hjk⟩ := (show ∀ i j : Fin 3, ∃ k, i≠k ∧ j≠k by decide +kernel) i j
    exact C.no_square (T.complete hik) (hi k hik.symm) (T.complete hjk) (hj k hjk.symm)
      (hx i) (hy j) (T.complete hij) (C.symm (hj i hij)) (hi j (Ne.symm hij)) e

def slot (f : V → Bit) (x : V) (i : Fin 3) (s : Bit) :=
  T.t i=x ∨ (T.out x ∧ f x=s ∧ ¬ C.E x (T.t i))

theorem slot_safe {f : V → Bit}
    (hf : ∀ {x y}, T.out x → T.out y → C.E x y → f x≠f y)
    {x y : V} {i : Fin 3} {s : Bit}
    (e : C.E x y) (hx : T.slot f x i s) (hy : T.slot f y i s) : False := by
  rcases hx with h|⟨hx,h₁,h₂⟩ <;> rcases hy with h'|⟨hy,h₃,h₄⟩
  · exact C.ne e (h.symm.trans h')
  · exact h₄ (h.symm ▸ C.symm e)
  · exact h₂ (h'.symm ▸ e)
  · exact hf hx hy e (h₁.trans h₃.symm)

end Tri
end Wheel

