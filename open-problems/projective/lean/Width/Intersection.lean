import Width.Map

/-! A purely graph-theoretic certificate excluding disjoint odd cycles.
    Each pair of vertex-disjoint edges satisfies a four-term parity
    equation. Summing that equation over a pair of cycles telescopes. -/
namespace Width

def Solid (F : MapData) (x y : V) (b : Bool) : Prop :=
  Edge F x y ∧ b = true

def Meet (F : MapData) :=
  ∀ (x y : V) (l m : List V), Walk (Solid F) x x true l → Walk (Solid F) y y true m →
    ∃ v, v ∈ l ∧ v ∈ m

section
variable {F : MapData}

theorem targets {x y : V} {s : Bool} {l : List V}
    (w : Walk (Solid F) x y s l) : x = y ∨ x ∈ l := by
  cases w with
  | nil => exact .inl rfl
  | cons => exact .inr (by simp)

theorem base_mem {x : V} {l : List V} (w : Walk (Solid F) x x true l) :
    x ∈ l := by
  generalize he : true = b at w
  cases w with
  | nil => contradiction
  | cons => simp

def Away (u v : V) (l : List V) := u ∉ l ∧ v ∉ l

def PairRule (F : MapData) (H K : V → V → V → Bool) : Prop :=
  ∀ u v x y, Edge F u v → Edge F x y → Away u v [x,y] →
    (K x y u ^^ K x y v) = (true ^^ H u v x ^^ H u v y)

private theorem add_both (a b c d p q r s : Bool)
    (e : (a ^^ b) = (true ^^ p ^^ q)) (f : (c ^^ d) = (s ^^ q ^^ r)) :
    ((a ^^ c) ^^ (b ^^ d)) = ((true ^^ s) ^^ p ^^ r) := by
  rw [← Bool.xor_assoc, Bool.xor_assoc a c b,
      Bool.xor_comm c b, ← Bool.xor_assoc a b c, Bool.xor_assoc _ c d, e, f]
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

theorem telescope {H K : V → V → V → Bool} (hr : PairRule F H K)
    {x y : V} {s : Bool} {l : List V} (w : Walk (Solid F) x y s l) :
    ∃ c : V → Bool, ∀ u v, Edge F u v → Away u v (y :: l) →
      (c u ^^ c v) = (s ^^ H u v x ^^ H u v y) := by
  induction w with
  | nil => exact ⟨fun _ => false, by simp⟩
  | @cons x y z i j l e t ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨e,rfl⟩ := e
    refine ⟨fun u => K x y u ^^ c u, ?_⟩
    intro u v uv away
    have hu := targets t
    have h₁ : Away u v [x,y] := by
      simp [Away] at *
      grind
    have h₂ : Away u v (z :: l) := by
      simp [Away] at *
      grind
    exact add_both _ _ _ _ _ _ _ _ (hr u v x y uv e h₁) (hc u v uv h₂)

theorem parity_along {x y : V} {s : Bool} {l : List V} (w : Walk (Solid F) x y s l)
    (c : V → Bool) (hc : ∀ u v, Edge F u v → u ∈ y :: l → v ∈ y :: l →
      (c u ^^ c v) = true) : (c x ^^ c y) = s := by
  induction w with
  | nil => simp
  | @cons x y z i j l e t ih =>
    obtain ⟨e,rfl⟩ := e
    have ht := ih (fun u v h hu hv =>
      hc u v h (by simp at *; grind) (by simp at *; grind))
    have he := hc x y e (by simp) (by have hh := targets t; simp; grind)
    rw [← he, ← ht]
    cases c x <;> cases c y <;> cases c z <;> rfl

theorem meet_of_pairRule {H K : V → V → V → Bool} (hr : PairRule F H K) : Meet F := by
  intro x y l m p q
  obtain ⟨c,hc⟩ := telescope hr q
  apply Classical.byContradiction
  intro no
  have dis (u : V) (hu : u ∈ x :: l) : u ∉ y :: m := by
    have hx := base_mem p
    have hy := base_mem q
    intro hm
    exact no ⟨u, by simp at *; grind, by simp at *; grind⟩
  have H := parity_along p c (fun u v e hu hv => by
    simpa using hc u v e ⟨dis u hu, dis v hv⟩)
  simp at H
end

structure Entry where
  a : V
  b : V
  h : Nat
  k : Nat
  deriving Inhabited

def Entry.matches (e : Entry) (x y : V) :=
  (x == e.a && y == e.b) || (x == e.b && y == e.a)

def bit (m : Nat) (x : V) : Bool := ((m >>> x.val) % 2 == 1)

def compatible (e f : Entry) :=
  e.a == f.a || e.a == f.b || e.b == f.a || e.b == f.b ||
  ((bit f.k e.a ^^ bit f.k e.b) == (true ^^ bit e.h f.a ^^ bit e.h f.b))

theorem compatible_eval {e f : Entry} (h : compatible e f)
    {u v x y : V} (eu : e.matches u v) (fx : f.matches x y)
    (away : Away u v [x,y]) :
    (bit f.k u ^^ bit f.k v) = (true ^^ bit e.h x ^^ bit e.h y) := by
  simp [Entry.matches] at eu fx
  rcases eu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases fx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Away] at away <;> simp [compatible,away] at h <;>
    simp only [Bool.xor_assoc] at * <;>
    first | exact h | simpa [Bool.xor_comm] using h

theorem meet_cert (F : MapData) (E : List Entry)
    (cover : ((darts F).all fun d => E.any fun e => e.matches d.1 d.2) = true)
    (pairs : (E.all fun e => E.all fun f => compatible e f) = true) : Meet F := by
  have choice : ∀ u v : V, ∃ e : Entry, Edge F u v → e ∈ E ∧ e.matches u v := by
    intro u v
    by_cases h : Edge F u v
    · obtain uv|vu := h
      · obtain ⟨e,he,m⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover _ uv)
        exact ⟨e,fun _ => ⟨he,m⟩⟩
      obtain ⟨e,he,m⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover _ vu)
      exact ⟨e,fun _ => ⟨he,by simp [Entry.matches] at *; grind⟩⟩
    exact ⟨default,fun e => False.elim (h e)⟩
  let w := fun u v => Classical.choose (choice u v)
  apply meet_of_pairRule (H := fun u v => bit (w u v).h) (K := fun u v => bit (w u v).k)
  intro u v x y uv xy away
  obtain ⟨eu,mu⟩ := Classical.choose_spec (choice u v) uv
  obtain ⟨ex,mx⟩ := Classical.choose_spec (choice x y) xy
  exact compatible_eval (List.all_eq_true.mp (List.all_eq_true.mp pairs _ eu) _ ex) mu mx away

end Width
