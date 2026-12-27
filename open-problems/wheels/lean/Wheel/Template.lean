import Wheel.Cover

namespace Wheel.Template

/-- Five positions, and two sides of eleven possible neighborhoods. -/
abbrev Node := Fin 5 ⊕ Fin 2 × Fin 11

abbrev Adj (i j : Fin 5) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨ (i.val=4 ∧ j.val=0) ∨ (i.val=0 ∧ j.val=4)

/-- Empty set, five singletons, then the five pairs around a position. -/
def sees (u : Fin 11) (i : Fin 5) : Bool :=
  if u.val=0 then false
  else if u.val≤5 then decide (u.val=i.val+1)
  else decide (Adj ⟨u.val-6,by omega⟩ i)

abbrev Compatible (u v : Fin 11) : Prop :=
  ∀ i, sees u i = true → sees v i ≠ true

def Edge : Node → Node → Prop
  | .inl i, .inl j => Adj i j
  | .inl i, .inr (_,u) => sees u i = true
  | .inr (_,u), .inl i => sees u i = true
  | .inr (s,u), .inr (t,v) => s≠t ∧ Compatible u v

def bits (b₀ b₁ b₂ b₃ b₄ : Bool) : Fin 5 → Bool :=
  ![b₀,b₁,b₂,b₃,b₄]

abbrev Independent (f : Fin 5 → Bool) : Prop :=
  ∀ i j, f i = true → f j = true → ¬Adj i j

set_option maxHeartbeats 1000000 in
theorem code (f : Fin 5 → Bool) (h : Independent f) :
    ∃ u : Fin 11, ∀ i, sees u i = f i := by
  have H : ∀ a b c d e : Bool, Independent (bits a b c d e) →
      ∃ u : Fin 11, ∀ i, sees u i = bits a b c d e i := by decide +kernel
  have h' : bits (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
    funext i
    fin_cases i <;> rfl
  have H' := H (f 0) (f 1) (f 2) (f 3) (f 4)
  rw [h'] at H'
  exact H' h

end Wheel.Template

