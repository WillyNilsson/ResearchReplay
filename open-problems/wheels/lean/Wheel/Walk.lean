import Wheel.Cover

namespace Wheel
variable {V : Type*}

def Walk (C : Config V) (x y : V) (n : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0=x ∧ f n=y ∧ ∀ i<n, C.E (f i) (f (i+1))

namespace Walk
variable {C : Config V} {x y z : V} {m n : ℕ}

theorem nil (C : Config V) (x : V) : Walk C x x 0 :=
  ⟨fun _ => x,rfl,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

theorem one (he : C.E x y) : Walk C x y 1 := by
  refine ⟨fun i => if i=0 then x else y,by simp,by simp,?_⟩
  intro i hi
  have : i = 0 := by omega
  simpa [this] using he

theorem rev (h : Walk C x y n) : Walk C y x n := by
  obtain ⟨f,h₀,hn,H⟩ := h
  refine ⟨fun i => f (n-i),by simpa,by simpa,?_⟩
  intro i hi
  have h' := C.symm (H (n-(i+1)) (by omega))
  rwa [show n-(i+1)+1=n-i by omega] at h'

theorem add (h : Walk C x y m) (h' : Walk C y z n) : Walk C x z (m+n) := by
  obtain ⟨f,h₀,hm,F⟩ := h
  obtain ⟨g,g₀,gn,G⟩ := h'
  refine ⟨fun i => if i≤m then f i else g (i-m), by simpa, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · have h' : n=0 := by omega
      subst n
      simp only [add_zero]
      exact hm.trans (g₀.symm.trans gn)
    · simpa
  · intro i hi
    dsimp only
    by_cases hlt : i<m
    · rw [if_pos (by omega),if_pos (by omega)]
      exact F i hlt
    by_cases he : i=m
    · subst i
      rw [if_pos (le_refl _),if_neg (by omega),hm,←g₀,show m+1-m=1 by omega]
      exact G 0 (by omega)
    rw [if_neg (by omega),if_neg (by omega),show i+1-m=i-m+1 by omega]
    exact G (i-m) (by omega)

theorem sub (f : ℕ → V) (h : ∀ i<n, C.E (f i) (f (i+1))) {i j : ℕ}
    (hi : i≤j) (hj : j≤n) : Walk C (f i) (f j) (j-i) := by
  refine ⟨fun k => f (i+k), by simp, by simp [Nat.add_sub_of_le hi], ?_⟩
  intro k hk
  simpa [Nat.add_assoc] using h (i+k) (by omega)

def component (C : Config V) (x : V) : {s : Set V // s.Nonempty} :=
  ⟨{y | ∃ n, Walk C x y n}, x, 0, nil C x⟩

theorem component_eq (he : C.E x y) : component C x=component C y := by
  apply Subtype.ext
  apply Set.ext
  intro z
  change (∃ n, Walk C x z n) ↔ ∃ n, Walk C y z n
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(one (C.symm he)).add h⟩
  · rintro ⟨n,h⟩
    exact ⟨_,(one he).add h⟩

def ClosedOdd (C : Config V) (n : ℕ) := n%2=1 ∧ ∃ x, Walk C x x n

theorem bipartite (h : ¬∃ n, ClosedOdd C n) : Split C.E (fun _ => True) := by
  classical
  let root : {s : Set V // s.Nonempty} → V := fun S => S.property.choose
  have hx (x : V) : ∃ n, Walk C x (root (component C x)) n :=
    (component C x).property.choose_spec
  choose len walks using hx
  refine ⟨fun x => if len x % 2=0 then 0 else 1, ?_⟩
  intro x y _ _ he
  have h' := walks x
  rw [component_eq he] at h'
  have walk := ((one he).add (walks y)).add h'.rev
  have hneq : (1+len y+len x)%2≠1 := fun eq => h ⟨_,eq,x,walk⟩
  dsimp only
  split_ifs <;> first | omega | exact zero_ne_one | exact one_ne_zero

end Walk

end Wheel

