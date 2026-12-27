import Wheel.OddRing

namespace Wheel
variable {V I : Type*}

def Split (E : V → V → Prop) (P : V → Prop) : Prop :=
  ∃ f : V → Bit, ∀ {x y}, P x → P y → E x y → f x ≠ f y

namespace OddRing
variable [Fintype I] [Fintype V] {C : Config V}

/-- Swanepoel's odd-cycle separation conclusion, without any
topological theorem. -/
theorem exterior (R : OddRing C I) : Split C.E R.out := by
  classical
  obtain ⟨r, hr⟩ := C.generic_exists
  have H (y : V) : ∃ bit : Bit, ∀ w, R.out y → R.out w → C.E y w →
      R.side r (C.dir y w) = bit := by
    by_cases h : ∃ z, R.out y ∧ R.out z ∧ C.E y z
    · obtain ⟨z,hy,hz,h₂⟩ := h
      exact ⟨R.side r (C.dir y z), fun w _ hw h₁ => R.side_eq hr hy hw hz h₁ h₂⟩
    · exact ⟨0,fun w hy hw h₁ => (h ⟨w,hy,hw,h₁⟩).elim⟩
  choose f hf using H
  refine ⟨f, ?_⟩
  intro x y hx hy he
  rw [←hf x y hx hy he, ←hf y x hy hx (C.symm he), C.rev x y, R.side_neg hr hx hy he]
  exact (show ∀ z : Bit, z≠z+1 by decide +kernel) _

end OddRing

end Wheel

