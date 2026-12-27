import Cube.Imports

/-! Strict and weak sign patterns of a real central arrangement. -/

namespace Cube

open Finset Submodule
open scoped Classical

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

abbrev Form (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] ℝ

/-- Value after orienting according to a proposed sign pattern. -/
def side (S : Finset E) (h : Form E) (x : E) : ℝ :=
  if x ∈ S then h x else -h x

def chambers (V : Finset E) : Finset (Finset E) :=
  V.powerset.filter fun S => ∃ h : Form E, ∀ x ∈ V, 0 < side S h x

def touches (V S : Finset E) (h : Form E) : Prop :=
  ∀ x ∈ V, 0 ≤ side S h x

def ties (V : Finset E) (h : Form E) : Finset E :=
  V.filter fun x => h x = 0

def closure (V A : Finset E) : Finset E :=
  V.filter fun x => x ∈ span ℝ (A : Set E)

/-- A family of nonzero forms meeting all closed chambers. -/
def Covers (V : Finset E) {M : Type*} (a : M → Form E) : Prop :=
  ∀ S ∈ chambers V, ∃ z, a z ≠ 0 ∧ touches V S (a z)

variable {V S T U A B : Finset E} {h g : Form E} {x : E}

@[simp] theorem mem_chambers :
    S ∈ chambers V ↔ S ⊆ V ∧ ∃ h : Form E, ∀ x ∈ V, 0 < side S h x := by
  simp [chambers]

omit [DecidableEq E] in
@[simp] theorem mem_ties : x ∈ ties V h ↔ x ∈ V ∧ h x = 0 := by
  simp [ties]

omit [DecidableEq E] in
@[simp] theorem mem_closure :
    x ∈ closure V A ↔ x ∈ V ∧ x ∈ span ℝ (A : Set E) := by
  simp [closure]

theorem side_zero : side S h x = 0 ↔ h x = 0 := by
  unfold side
  split <;> simp

theorem side_neg : side S (-h) x = -side S h x := by
  unfold side
  split <;> simp

theorem side_comb (t : ℝ) :
    side S (h + t • g) x = side S h x + t * side S g x := by
  unfold side
  split <;> simp
  ring

theorem side_agrees (hs : 0 ≤ side S h x) (hx : h x ≠ 0) : x ∈ S ↔ 0 < h x := by
  unfold side at hs
  split at hs
  · exact iff_of_true ‹x ∈ S› (lt_of_le_of_ne hs hx.symm)
  · exact iff_of_false ‹x ∉ S› (not_lt.mpr (neg_nonneg.mp hs))

omit [DecidableEq E] in
theorem vanishes (hV : span ℝ (V : Set E) = ⊤) (hh : ∀ x ∈ V, h x = 0) : h = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hV]
  exact span_le.mpr fun x hx => LinearMap.mem_ker.mpr (hh x hx)

omit [DecidableEq E] in
theorem detects (hV : span ℝ (V : Set E) = ⊤) (hh : h ≠ 0) : ∃ x ∈ V, h x ≠ 0 := by
  by_contra! hno
  exact hh (vanishes hV hno)

theorem weak_prod (hh : ∀ x ∈ V, 0 < side S h x) (hg : ∀ x ∈ V, 0 ≤ g x * h x) :
    touches V S g := by
  intro x hx
  specialize hh x hx
  specialize hg x hx
  unfold side at *
  split at hh <;> simp only [*, if_true, if_false]
  · exact nonneg_of_mul_nonneg_left hg hh
  · exact nonneg_of_mul_nonneg_left (by simpa using hg : 0 ≤ -g x * -h x) hh

/-- Restricting the ground set preserves chamber feasibility. -/
theorem restrict_chamber (hA : A ⊆ V) (hs : S ∈ chambers V) :
    A ∩ S ∈ chambers A := by
  obtain ⟨_, h, hh⟩ := mem_chambers.mp hs
  refine mem_chambers.mpr ⟨inter_subset_left, h, fun x hx => ?_⟩
  simpa [side, hx] using hh x (hA hx)

/-- On all untied coordinates a weakly compatible sign pattern is prescribed. -/
theorem agreed_off_ties (hs : S ∈ chambers V) (ht : T ∈ chambers V)
    (hs' : touches V S h) (ht' : touches V T h)
    (he : ties V h ∩ S = ties V h ∩ T) : S = T := by
  ext x
  by_cases hx : x ∈ V
  · by_cases hz : h x = 0
    · have htie : x ∈ ties V h := mem_ties.mpr ⟨hx, hz⟩
      simpa [htie] using (show x ∈ ties V h ∩ S ↔ x ∈ ties V h ∩ T by rw [he])
    · exact (side_agrees (hs' x hx) hz).trans (side_agrees (ht' x hx) hz).symm
  · exact iff_of_false (fun h => hx ((mem_chambers.mp hs).1 h))
      (fun h => hx ((mem_chambers.mp ht).1 h))

def touching (V : Finset E) (h : Form E) : Finset (Finset E) :=
  (chambers V).filter fun S => touches V S h

@[simp] theorem mem_touching :
    S ∈ touching V h ↔ S ∈ chambers V ∧ touches V S h := by
  simp [touching]

theorem touching_count (V : Finset E) (h : Form E) :
    (touching V h).card ≤ (chambers (ties V h)).card := by
  apply card_le_card_of_injOn (fun S => ties V h ∩ S)
  · exact fun S hs => restrict_chamber (filter_subset _ V) (mem_touching.mp hs).1
  · intro S hs T ht he
    obtain ⟨hs, hs'⟩ := mem_touching.mp hs
    obtain ⟨ht, ht'⟩ := mem_touching.mp ht
    exact agreed_off_ties hs ht hs' ht' he

end
end Cube
