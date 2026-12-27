import Scale.Basic
import Mathlib.Data.ZMod.Basic

/-! Mod-two cochains on finite sets of natural-number labels. A cone
operator contracts the augmented cochain complex at a chosen label. -/
namespace Scale.Parity
open Finset
abbrev F := ZMod 2
abbrev Cochain := Finset ℕ → F

@[simp] theorem twice (x : F) : x+x=0 := by
  have h : (2:F)=0 := by decide
  rw [← two_mul,h,zero_mul]

theorem cancel {x y : F} (h : x+y=0) : x=y := by
  exact add_right_cancel (h.trans (twice y).symm)

def cone (c : ℕ) (f : Cochain) : Cochain :=
  fun s ↦ if c ∈ s then 0 else f (insert c s)

def cob (f : Cochain) : Cochain := fun s ↦ ∑ j ∈ s, f (s.erase j)

theorem cone_add (c : ℕ) (f g : Cochain) :
    cone c (f+g) = cone c f + cone c g := by
  funext s
  simp only [cone,Pi.add_apply]
  split <;> simp

theorem cone_cob (c : ℕ) (f : Cochain) :
    cone c (cob f) = f + cob (cone c f) := by
  funext s
  rw [Pi.add_apply]
  by_cases hc : c ∈ s
  · have eq : cob (cone c f) s = f s := by
      unfold cob
      rw [sum_eq_single_of_mem c hc]
      · simp [cone,insert_erase hc]
      intro j _ hj
      simp [cone,hc,hj.symm]
    simp [cone, hc, eq]
  have hu : ∑ j ∈ s, f ((insert c s).erase j) = cob (cone c f) s := by
    unfold cob
    apply sum_congr rfl
    intro j hj
    have ne : c≠j := by rintro rfl; contradiction
    rw [erase_insert_of_ne ne]
    simp [cone,hc]
  rw [cone, if_neg hc, cob, sum_insert hc, erase_insert hc, hu]

@[simp] theorem cob_singleton (f : Cochain) (x : ℕ) :
    cob f {x} = f ∅ := by simp [cob]

def full (n : ℕ) : Cochain := fun s ↦ if s = range (n+1) then 1 else 0

theorem cob_full {n : ℕ} {s : Finset ℕ} (h : ∀ i ∈ s, i ≤ n+1) :
    cob (full n) s = full (n+1) s := by
  have miss (j : ℕ) (hj : j ∈ s) (hne : j ≠ n+1) :
      full n (s.erase j) = 0 := by
    have hh := h j hj
    have hne' : s.erase j ≠ range (n+1) := by
      intro he
      have : j ∈ s.erase j := by rw [he]; exact mem_range.mpr (by omega)
      exact notMem_erase _ _ this
    simp [full,hne']
  unfold cob
  by_cases hn : n+1 ∈ s
  · rw [sum_eq_single_of_mem (n+1) hn miss]
    have eq : s.erase (n+1) = range (n+1) ↔ s=range (n+1+1) := by
      constructor
      · intro hh
        rw [range_add_one, ← hh,insert_erase hn]
      intro hh
      rw [hh,range_add_one,erase_insert (by simp)]
    simp only [full,eq]
  rw [sum_eq_zero (fun j hj ↦ miss j hj (by rintro rfl; contradiction))]
  have hh : s ≠ range (n+1+1) := by
    intro he; apply hn; rw [he]; simp
  simp [full,hh]

end Scale.Parity
