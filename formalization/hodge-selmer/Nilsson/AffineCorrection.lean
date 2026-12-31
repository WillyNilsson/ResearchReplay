module

public import Nilsson.AffineLadder
import Mathlib.Tactic.Abel

/-!
Direct integral corrections in the affine exterior power.
In a nonterminal term the predecessor slot fᵢ is replaced by
fᵢ−hᵢ₊₁. Its image under the generator is exactly fᵢ, removing the
double replacement and making the translation vanish by alternation.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

variable {m : ℕ}

theorem eq_current (i j k : Fin m) (t : Fin (m+2)) (ht : t ≠ slot i) :
    target i j k t = rung i j k t := by
  have e := congrFun (replace_current i j k) t
  rwa [Function.update_of_ne ht] at e

theorem eq_prev (i s j k : Fin m) (his : i.val+1 = s.val) (hsj : s ≤ j)
    (t : Fin (m+2)) (ht : t ≠ slot s) :
    target s j k t = rung i j k t := by
  have e := congrFun (replace_prev i s j k his hsj) t
  rwa [Function.update_of_ne ht] at e

theorem G_row (i s j t : Fin m) (his : i.val+1 = s.val) (ht : t ≠ s) (hti : t ≠ i) :
    G i (e (row i j t)) = e (row i j t) := by
  unfold row
  split
  · next h =>
    apply G_f_other
    intro he
    have e : (prev t).val = t.val-1 := rfl
    omega
  · rw [G_u, ite_eq_right (Ne.symm hti), add_zero]

def middle (i j k : Fin m) :=
  Function.update (e ∘ rung i j k) (slot i) (e (u i) + e (h i))

def shifted (i j k : Fin m) :=
  Function.update (middle i j k) 0 (e o + e (f i))

theorem middle_wedge (i j k : Fin m) :
    ιMulti ℚ (m+2) (middle i j k) = term (rung i j k) + term (target i j k) := by
  apply one_change _ (slot i)
  · simp [middle,rung,row,target]
  intro t ht
  simp only [middle, Function.update_of_ne ht, Function.comp_apply, eq_current i j k t ht,
    and_self]

theorem next_slot (i s j k : Fin m) (his : i.val+1 = s.val) (hsj : s ≤ j) :
    rung i j k (slot s) = f i := by
  have he := congrFun (replace_prev i s j k his hsj) (slot s)
  rw [Function.update_self] at he
  exact he.symm

theorem shifted_wedge (i s j k : Fin m) (his : i.val+1 = s.val) (hsj : s ≤ j) :
    ιMulti ℚ (m+2) (shifted i j k) = term (rung i j k) + term (target i j k) := by
  have h0 : middle i j k 0 = e o := by
    rw [middle, Function.update_of_ne (slot_ne_zero i).symm]; rfl
  have h1 : middle i j k (slot s) = e (f i) := by
    rw [middle, Function.update_of_ne (mt slot_inj.mp (show s ≠ i by omega)),
      Function.comp_apply, next_slot i s j k his hsj]
  rw [shifted, (ιMulti ℚ (m+2)).map_update_add, ← h0, ← h1, Function.update_eq_self,
    (ιMulti ℚ (m+2)).map_update_self _ (slot_ne_zero s).symm, add_zero, middle_wedge]

theorem shifted_off (i s j k : Fin m) (his : i.val+1 = s.val) (hik : i ≠ k)
    (t : Fin (m+2)) : t ≠ slot s → G i (e (rung i j k t)) = shifted i j k t := by
  refine Fin.cases (by intro _; rw [shifted,Function.update_self]; exact G_o _) (fun a => ?_) t
  refine Fin.cases (by
    intro _
    rw [shifted, Function.update_of_ne (Fin.succ_ne_zero _), middle,
      Function.update_of_ne (slot_ne_one i).symm]
    exact G_f_other _ _ hik) (fun b => ?_) a
  change slot b ≠ slot s → G i (e (rung i j k (slot b))) = shifted i j k (slot b)
  intro hb
  rw [shifted, Function.update_of_ne (slot_ne_zero b), middle]
  by_cases hi : b = i
  · subst b
    simp [rung,row,G_u]
  rw [Function.update_of_ne (mt slot_inj.mp hi)]
  exact G_row i s j b his (mt slot_inj.mpr hb) hi

/-- Boundary identity at every interior position of a string. -/
theorem interior (i s j k : Fin m) (his : i.val+1 = s.val) (hsj : s ≤ j) (hik : i ≠ k) :
    dg i (term (rung i j k) - term (target s j k)) =
      term (target i j k) + term (target s j k) := by
  have he : exteriorPower.map (m+2) (G i) (term (rung i j k)) =
      ιMulti ℚ (m+2) (shifted i j k) +
      exteriorPower.map (m+2) (G i) (term (target s j k)) := by
    rw [term,term,map_apply_ιMulti,map_apply_ιMulti]
    apply one_change _ (slot s)
    · simp only [Function.comp_apply, next_slot i s j k his hsj, G_f_next i s his,
        shifted, Function.update_of_ne (slot_ne_zero s), middle,
        Function.update_of_ne (mt slot_inj.mp (show s ≠ i by omega))]
      simp [target]
    intro t ht
    simp only [Function.comp_apply, eq_prev i s j k his hsj t ht,
      shifted_off i s j k his hik t ht, and_self]
  rw [dg, LinearMap.sub_apply, LinearMap.id_apply, map_sub, he,
    shifted_wedge i s j k his hsj]
  abel

end Nilsson.Affine
