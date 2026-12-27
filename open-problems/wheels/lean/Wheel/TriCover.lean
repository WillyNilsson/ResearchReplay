import Wheel.Triangle

namespace Wheel.Tri
variable {V : Type*} [Fintype V] {C : Config V} (T : Tri C)
include T

theorem single : Cover C.E 4 1 := by
  obtain ⟨f,hf⟩ := T.split
  have H : ∃ s : Bit, ∀ x, (∀ i, C.E x (T.t i)) → f x=s := by
    by_cases h : ∃ x, ∀ i, C.E x (T.t i)
    · obtain ⟨x,hx⟩ := h
      exact ⟨f x,fun y hy => congrArg f (T.common_unique hy hx)⟩
    · exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨s,hs⟩ := H
  let L : V → Option (Fin 3) → Prop := fun x i => match i with
    | none => T.out x ∧ f x=s
    | some j => T.slot f x j (s+1)
  apply Cover.single (by simp) L
  · intro x
    by_cases hx : T.out x
    · by_cases eq : f x=s
      · exact ⟨none,hx,eq⟩
      have h : ¬∀ i, C.E x (T.t i) := fun h => eq (hs x h)
      push Not at h
      obtain ⟨i,hi⟩ := h
      have hbit := (show ∀ x y : Bit, x≠y → x=y+1 by decide +kernel) (f x) s eq
      exact ⟨some i,Or.inr ⟨hx,hbit,hi⟩⟩
    · obtain ⟨i,hi⟩ := T.not_out hx
      exact ⟨some i,Or.inl hi⟩
  · intro x y i he h₁ h₂
    cases i with
    | none => exact hf h₁.1 h₂.1 he (h₁.2.trans h₂.2.symm)
    | some j => exact T.slot_safe hf he h₁ h₂

theorem double (h : ¬Tet C.E) : Cover C.E 7 2 := by
  obtain ⟨f,hf⟩ := T.split
  let L : V → Option (Fin 3 × Bit) → Prop := fun x i => match i with
    | none => T.rigid x
    | some (j,s) => T.slot f x j s
  apply Cover.double (by change Fintype.card (Option (Fin 3 × Fin 2))=7; simp) L
  · intro x
    by_cases hx : T.out x
    · obtain ⟨i,hi⟩ := T.missing h x
      have hl : L x (some (i,f x)) := Or.inr ⟨hx,rfl,hi⟩
      by_cases h' : T.rigid x
      · exact ⟨some (i,f x),none,hl,h',by simp⟩
      have h'' : ¬∀ j, j≠i → C.E x (T.t j) := fun he => h' ⟨hx,i,he⟩
      push Not at h''
      obtain ⟨j,hji,hj⟩ := h''
      exact ⟨some (i,f x),some (j,f x),hl,Or.inr ⟨hx,rfl,hj⟩,by simp [Ne.symm hji]⟩
    · obtain ⟨i,hi⟩ := T.not_out hx
      exact ⟨some (i,0),some (i,1),Or.inl hi,Or.inl hi,by simp⟩
  · intro x y i he h₁ h₂
    rcases i with _|⟨j,s⟩
    · exact T.rigid_disjoint h he h₁ h₂
    · exact T.slot_safe hf he h₁ h₂

end Wheel.Tri

