import Layers.Distance

/-!
# Counts in a row
-/
open Set
namespace Layers

variable {x y : ArrayOfWords} {i j t b k : ℕ}

theorem row_get (hi : i < x.length) : row x i = x[i] := by
  simp [row, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem row_mem (hi : i < x.length) : row x i ∈ x := by
  rw [row_get hi]; exact List.getElem_mem hi

theorem count_zero {w : Word} {s : ℕ} (h : ∀ a ∈ w, s < a) : count w s = 0 :=
  List.countP_eq_zero.mpr fun a ha he ↦ (h a ha).not_ge (of_decide_eq_true he)

theorem count_full (w : Word) : ∃ s, count w s = w.length := by
  obtain ⟨s, hs⟩ := w.finite_toSet.bddAbove
  exact ⟨s, List.countP_eq_length.mpr fun a ha ↦ decide_eq_true (hs ha)⟩

theorem token_ends (x : ArrayOfWords) (i t : ℕ) (h : t ≤ (row x i).length) :
    ∃ s, token x i t s = t := by
  obtain ⟨s,hs⟩ := count_full (row x i)
  exact ⟨s, by simp [token, hs, h]⟩

theorem token_zero (hx : Valid x) (hi : i < x.length) {s : ℕ}
    (h : s < (row x i).length) : token x i t s = 0 := by
  have hh := count_zero (w := row x i) fun a ha ↦ h.trans (hx.high i hi a ha)
  simp [token,hh]

end Layers
