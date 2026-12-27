import Scale.Stokes
import Mathlib.Data.Fintype.BigOperators

/-! Summing a unit cubical boundary on an odd grid leaves the box
boundary. All inactive coordinates are repeated an odd number of times. -/
namespace Scale.Parity
open Finset
variable {k N : ℕ}

abbrev Offsets (k N : ℕ) := Fin k → Fin N

def shift (a : Point k) (I : Axes k) (w : Offsets k N) : Point k :=
  fun i ↦ if i ∈ I then a i + w i else a i

theorem sum_update (hN : (N : F)=1) (i : Fin k) (G : Offsets k N → F) :
    ∑ w, G w = ∑ w, ∑ t : Fin N, G (Function.update w i t) := by
  let sw (p : Offsets k N × Fin N) := (Function.update p.1 i p.2, p.1 i)
  have he : Function.Involutive sw := by
    intro p
    simp [sw,Function.update_idem]
  have h := Equiv.sum_comp (he.toPerm _) (fun p ↦ G p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change (∑ w, ∑ t, G (Function.update w i t)) = ∑ w, ∑ _t : Fin N, G w at h
  rw [h]
  simp [nsmul_eq_mul,hN]

theorem telescope (g : ℕ → F) (N : ℕ) :
    ∑ t : Fin N, (g t + g (t.val+1)) = g 0 + g N := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ g j + g (j+1))]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, add_assoc,← add_assoc (g N),twice,zero_add]

theorem shift_update {I : Axes k} {i : Fin k} (hi : i ∈ I)
    (a : Point k) (w : Offsets k N) (t : Fin N) :
    shift a I (Function.update w i t) = inc (shift a (I.erase i) w) i t.val := by
  funext j
  by_cases e : j=i
  · subst j; simp [inc,shift,hi]
  simp [inc,shift,e]

theorem shift_step {I : Axes k} {i : Fin k} (hi : i ∉ I)
    (a : Point k) (w : Offsets k N) (t : ℕ) :
    inc (shift a I w) i t = shift (inc a i t) I w := by
  funext j
  by_cases e : j=i
  · subst j; simp [inc,shift,hi]
  simp [inc,shift,e]

theorem inc_inc (a : Point k) (i : Fin k) (t : ℕ) :
    inc (inc a i t) i 1 = inc a i (t+1) := by
  funext j
  by_cases e : j=i <;> simp [inc,e,add_assoc]

theorem telescope_axis (hN : (N:F) = 1) {I : Axes k} {i : Fin k} (hi : i ∈ I)
    (a : Point k) (G : Point k → F) :
    (∑ w : Offsets k N, (G (shift a I w) + G (inc (shift a I w) i 1))) =
      (∑ w : Offsets k N, G (shift a (I.erase i) w)) +
      (∑ w : Offsets k N, G (shift (inc a i N) (I.erase i) w)) := by
  rw [sum_update hN i, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  simp only [shift_update hi,inc_inc]
  have ht := telescope (fun t ↦ G (inc (shift a (I.erase i) w) i t)) N
  rw [inc_zero, shift_step (notMem_erase i I)] at ht
  exact ht

def batch (N : ℕ) (G : Faces k F) (a : Point k) (I : Axes k) :=
  ∑ w : Offsets k N, G (shift a I w) I

theorem batch_bd (hN : (N:F)=1) (G : Faces k F) (a : Point k) (I : Axes k) :
    batch N (bd G) a I = ∑ i ∈ I, (batch N G a (I.erase i) +
      batch N G (inc a i N) (I.erase i)) := by
  unfold batch bd
  rw [sum_comm]
  exact sum_congr rfl fun i hi ↦ telescope_axis hN hi a (fun z ↦ G z (I.erase i))

end Scale.Parity
