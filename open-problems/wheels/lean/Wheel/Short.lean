import Wheel.Walk
import Wheel.Triangle

namespace Wheel
variable {V : Type*}

structure Short (C : Config V) (n : ℕ) where
  odd : n%2=1
  five : 5 ≤ n
  f : ℕ → V
  closed : f n=f 0
  next : ∀ i<n, C.E (f i) (f (i+1))
  least : ∀ m, Walk.ClosedOdd C m → n≤m

namespace Short
variable {C : Config V} {n : ℕ} (R : Short C n)

theorem exists_or (C : Config V) (ht : ¬Nonempty (Tri C)) :
    Split C.E (fun _ => True) ∨ ∃ n, Nonempty (Short C n) := by
  classical
  by_cases h : ∃ n, Walk.ClosedOdd C n
  · right
    have H := Nat.find_spec h
    let n := Nat.find h
    have hmin : ∀ m, Walk.ClosedOdd C m → n≤m := fun m hm => Nat.find_min' h hm
    change Walk.ClosedOdd C n at H
    obtain ⟨hn,x,f,h₀,h₁,F⟩ := H
    have e : f n=f 0 := h₁.trans h₀.symm
    have h5 : 5≤n := by
      by_contra h'
      have h13 : n=1 ∨ n=3 := by omega
      rcases h13 with h13|h13
      · rw [h13] at e
        exact C.ne (F 0 (by omega)) e.symm
      · rw [h13] at e
        have h01 : C.E (f 0) (f 1) := F 0 (by omega)
        have h12 : C.E (f 1) (f 2) := F 1 (by omega)
        have h20 : C.E (f 2) (f 0) := by rw [←e];exact F 2 (by omega)
        apply ht
        refine ⟨⟨fun i => f i.1,?_⟩⟩
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact h01 | exact h12 | exact h20 | exact C.symm h01 | exact C.symm h12 | exact C.symm h20
    exact ⟨n,⟨⟨hn,h5,f,e,F,hmin⟩⟩⟩
  · exact Or.inl (Walk.bipartite h)

def pos (i : Fin n) : V := R.f i.1

theorem gaps {i j : Fin n} {l : ℕ} (h : i.val≤j.val) (w : Walk C (R.pos i) (R.pos j) l) :
    (j.val-i.val ≤ l ∧ (j.val-i.val+l)%2=0) ∨
    (n-(j.val-i.val) ≤ l ∧ (n-(j.val-i.val)+l)%2=0) := by
  have H := R.odd
  have A : Walk C (R.pos i) (R.pos j) (j.val-i.val) :=
    Walk.sub R.f R.next h (Nat.le_of_lt j.isLt)
  have B : Walk C (R.pos j) (R.pos i) (n-(j.val-i.val)) := by
    have w₁ := Walk.sub R.f R.next j.isLt.le (Nat.le_refl n)
    rw [R.closed] at w₁
    have w₂ := Walk.sub R.f R.next (Nat.zero_le i.val) i.isLt.le
    rw [show n-(j.val-i.val)=n-j.val+(i.val-0) by omega]
    exact w₁.add w₂
  have h₁ (e : (j.val-i.val+l)%2=1) := R.least _ ⟨e,_,A.add w.rev⟩
  have h₂ (e : (n-(j.val-i.val)+l)%2=1) := R.least _ ⟨e,_,B.add w⟩
  omega

theorem inj : Function.Injective R.pos := by
  have H {i j : Fin n} (h : i.val≤j.val) (he : R.pos i=R.pos j) : i=j := by
    have w : Walk C (R.pos i) (R.pos j) 0 := he ▸ Walk.nil C _
    have hg := R.gaps h w
    omega
  intro i j he
  rcases Nat.le_total i.val j.val with h|h
  · exact H h he
  · exact (H h he.symm).symm

theorem rotate (i : Fin n) :
    ((finRotate n i).val=i.val+1) ∨ (i.val+1=n ∧ (finRotate n i).val=0) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [coe_finRotate]
    split_ifs with h
    · right; simp [h]
    · exact Or.inl rfl

theorem edge (i : Fin n) : C.E (R.pos i) (R.pos (finRotate n i)) := by
  unfold pos
  rcases rotate i with h|⟨h,h'⟩
  · rw [h]; exact R.next i i.isLt
  · rw [h',←R.closed,←congrArg R.f h]; exact R.next i i.isLt

def ring : OddRing C (Fin n) where
  pos := R.pos
  next := finRotate n
  odd := by
    rw [Fintype.card_fin]
    exact ⟨n/2, by have := R.odd; omega⟩
  edge := R.edge
  turn := by
    intro i
    apply R.inj.ne
    intro h
    have H := rotate ((finRotate n).symm i)
    rw [Equiv.apply_symm_apply,h] at H
    have H' := rotate i
    have hn := R.five
    omega

end Short

end Wheel

