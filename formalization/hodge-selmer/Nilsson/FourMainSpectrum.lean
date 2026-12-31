module

public import Nilsson.FourMainCompare
public import Mathlib.Tactic.Linarith

/-! # The common-sign rule in a three-slot comparison -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

/-- The unshifted spectrum and the scalar selected to obtain a
weight-one column. A singleton unshifted spectrum must be zero,
from vanishing trace on the semisimple Lie algebra. -/
structure Spectrum where
  S : Set ℚ
  c : ℚ
  inhabited : S.Nonempty
  weight : ∀ x ∈ S, x + c = 1 ∨ x + c = -1
  traceZero : ∀ x, (∀ y ∈ S, y = x) → x = 0

namespace Spectrum
variable (X Y Z : Spectrum)

def Active := ∃ x ∈ X.S, ∃ y ∈ X.S, y ≠ x

theorem zero (h : ¬ X.Active) : ∀ x ∈ X.S, x = 0 :=
  fun x hx => X.traceZero x fun y hy => by_contra fun he => h ⟨x,hx,y,hy,he⟩

theorem inactive (h : ¬ X.Active) : 0 ∈ X.S ∧ (X.c = 1 ∨ X.c = -1) := by
  obtain ⟨x,hx⟩ := X.inhabited
  rw [X.zero h x hx] at hx
  exact ⟨hx,by simpa using X.weight _ hx⟩

theorem active (h : X.Active) : (1-X.c) ∈ X.S ∧ (-1-X.c) ∈ X.S := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  rcases X.weight _ hx with h|h <;> rcases X.weight _ hy with k|k
  · exact (he (by linarith)).elim
  · exact ⟨by rwa [show 1-X.c = x by linarith],by rwa [show -1-X.c = y by linarith]⟩
  · exact ⟨by rwa [show 1-X.c = y by linarith],by rwa [show -1-X.c = x by linarith]⟩
  exact (he (by linarith)).elim

theorem one_active (h : ∀ x ∈ X.S, ∀ y ∈ Y.S, x + y ∈ Z.S)
    (hx : X.Active) : ¬ Y.Active := by
  intro hy
  obtain ⟨a,b⟩ := X.active hx
  obtain ⟨c,d⟩ := Y.active hy
  rcases Z.weight _ (h _ a _ c) with e|e <;>
    rcases Z.weight _ (h _ b _ d) with f|f <;> linarith

theorem shift (h : X.S ⊆ Y.S) (hx : X.Active) : X.c = Y.c := by
  obtain ⟨a,b⟩ := X.active hx
  rcases Y.weight _ (h a) with e|e <;> rcases Y.weight _ (h b) with f|f <;> linarith

/-- At each place the three-slot comparison has exponent ±1.
For the inactive case only one input sign needs to equal the output. -/
theorem step (h : ∀ x ∈ X.S, ∀ y ∈ Y.S, x + y ∈ Z.S)
    (common : ¬ X.Active → ¬ Y.Active → X.c = Z.c)
    (b : ℤ) (hb : (b:ℚ) = Z.c - X.c - Y.c) : b = 1 ∨ b = -1 := by
  have he : (b:ℚ) = 1 ∨ (b:ℚ) = -1 := by
    by_cases hx : X.Active
    · obtain ⟨a,c⟩ := Y.inactive (X.one_active Y Z h hx)
      have := X.shift Z (fun x ex => by simpa using h x ex 0 a) hx
      rcases c with e|e <;> first | left; linarith | right; linarith
    obtain ⟨a,c⟩ := X.inactive hx
    by_cases hy : Y.Active
    · have := Y.shift Z (fun y ey => by simpa using h 0 a y ey) hy
      rcases c with e|e <;> first | left; linarith | right; linarith
    have := common hx hy
    rcases (Y.inactive hy).2 with e|e <;> first | left; linarith | right; linarith
  exact_mod_cast he

end Spectrum
end Nilsson.FourMain

#print axioms Nilsson.FourMain.Spectrum.one_active
#print axioms Nilsson.FourMain.Spectrum.step
