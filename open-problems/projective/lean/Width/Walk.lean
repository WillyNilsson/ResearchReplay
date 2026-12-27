import Std
/-! Signed walks. The list records the vertex at the start of every step.
    A closed walk therefore records each cyclic position once. -/
namespace Width

inductive Walk {V : Type} (R : V → V → Bool → Prop) :
    V → V → Bool → List V → Prop
  | nil (x : V) : Walk R x x false []
  | cons {x y z a b l} (step : R x y a) (rest : Walk R y z b l) :
      Walk R x z (a ^^ b) (x :: l)

variable {V : Type} {R : V → V → Bool → Prop} {x y z : V}
  {a b : Bool} {l m : List V}

theorem Walk.append (p : Walk R x y a l) (q : Walk R y z b m) :
    Walk R x z (a ^^ b) (l ++ m) := by
  induction p with
  | nil => simpa
  | cons e _ ih =>
    rw [Bool.xor_assoc, List.cons_append]
    exact .cons e (ih q)

theorem Walk.reverse (symm : ∀ u v c, R u v c → R v u c)
    (p : Walk R x y a l) : ∃ m, Walk R y x a m := by
  induction p with
  | nil => exact ⟨[], .nil _⟩
  | @cons u v w i j l e _ ih =>
    obtain ⟨m, hm⟩ := ih
    have hh := hm.append (.cons (symm _ _ _ e) (.nil _))
    exact ⟨_, by simpa [Bool.xor_comm] using hh⟩

theorem Walk.split (w : V) (p : Walk R x z a (l ++ w :: m)) :
    ∃ b c, a = (b ^^ c) ∧ Walk R x w b l ∧ Walk R w z c (w :: m) := by
  induction l generalizing x a with
  | nil =>
    cases p with
    | cons h t => exact ⟨false,_, by simp, .nil _, .cons h t⟩
  | cons u l ih =>
    cases p with
    | cons h t =>
      obtain ⟨b,c,rfl,L,R⟩ := ih t
      exact ⟨_,c, (Bool.xor_assoc _ _ _).symm, .cons h L, R⟩

private theorem duplicate [DecidableEq V] (L : List V) (h : ¬L.Nodup) :
    ∃ l v m n, L = l ++ v :: (m ++ v :: n) := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a ∈ t
    · obtain ⟨m,n,rfl⟩ := List.append_of_mem ha
      exact ⟨[],a,m,n,rfl⟩
    · obtain ⟨l,v,m,n,rfl⟩ := ih (fun ht => h (List.nodup_cons.mpr ⟨ha,ht⟩))
      exact ⟨a :: l,v,m,n,rfl⟩

theorem length_le [DecidableEq V] {l S : List V} (nd : l.Nodup)
    (hs : ∀ x ∈ l, x ∈ S) : l.length ≤ S.length := by
  induction l generalizing S with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp nd
    have h₀ := hs a (by simp)
    have h₁ := ih (S := S.erase a) ht (by
      intro b hb
      have h₂ : b ≠ a := fun e => ha (e ▸ hb)
      exact (List.mem_erase_of_ne h₂).mpr (hs b (by simp [hb])))
    rw [List.length_erase_of_mem h₀] at h₁
    cases S with
    | nil => simp at h₀
    | cons => simpa using h₁

/-- If every odd signed loop uses at least r steps, a restriction to fewer
    than r vertices has no such loop. -/
theorem small [DecidableEq V] {S : List V}
    (inside : ∀ x y b, R x y b → x ∈ S)
    (short : ∀ x l, Walk R x x true l → S.length < l.length)
    (p : Walk R x x true l) : False := by
  suffices ∀ n : Nat, ∀ x l, l.length = n → Walk R x x true l → False from
    this _ _ _ rfl p
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x L len h
    have covered : ∀ v ∈ L, v ∈ S := by
      intro v hv
      obtain ⟨m,r,rfl⟩ := List.append_of_mem hv
      obtain ⟨_,_,_,_,P⟩ := h.split v
      cases P with
      | cons e _ => exact inside _ _ _ e
    by_cases nd : L.Nodup
    · exact Nat.not_lt_of_le (length_le nd covered) (short x _ h)
    obtain ⟨l,v,m,t,rfl⟩ := duplicate L nd
    obtain ⟨a,b,hab,P,H⟩ := h.split v
    change Walk R v x b ((v :: m) ++ v :: t) at H
    obtain ⟨c,d,hcd,C,D⟩ := H.split v
    simp only [List.length_append, List.length_cons] at len
    cases c with
    | true =>
      exact ih _ (by simp; omega) v (v :: m) rfl C
    | false =>
      have hd : (a ^^ d) = true := by simpa [hcd] using hab.symm
      have H' := P.append D
      rw [hd] at H'
      exact ih _ (by simp; omega) x (l ++ v :: t) rfl H'

def reaches (R : V → V → Bool → Prop) (x y : V) : Prop :=
  ∃ a l, Walk R x y a l

theorem sign_potential (symm : ∀ x y b, R x y b → R y x b)
    (balanced : ∀ x l, Walk R x x true l → False) :
    ∃ p : V → Bool, ∀ x y b, R x y b → (p x ^^ p y) = b := by
  classical
  have some : ∀ x, ∃ y, reaches R x y := fun x => ⟨x,false,[],.nil x⟩
  let root := fun x => Classical.choose (some x)
  have path : ∀ x, ∃ a l, Walk R x (root x) a l :=
    fun x => Classical.choose_spec (some x)
  let p := fun x => Classical.choose (path x)
  refine ⟨p, ?_⟩
  intro x y b e
  have heq : reaches R x = reaches R y := by
    funext z
    apply propext
    constructor
    · rintro ⟨i,l,P⟩
      exact ⟨_,_,.cons (symm _ _ _ e) P⟩
    · rintro ⟨i,l,P⟩
      exact ⟨_,_,.cons e P⟩
  have roots : root x = root y := by
    unfold root
    congr 1
  obtain ⟨l,hl⟩ : ∃ l, Walk R x (root x) (p x) l := Classical.choose_spec (path x)
  obtain ⟨m,hm⟩ : ∃ m, Walk R y (root y) (p y) m := Classical.choose_spec (path y)
  rw [roots] at hl
  obtain ⟨r, hr⟩ := hl.reverse symm
  have loop := (Walk.cons e hm).append hr
  cases hx : p x <;> cases hy : p y <;> cases hb : b <;>
    first | rfl | exact False.elim (balanced x _ (by simpa [hx,hy,hb] using loop))

end Width
