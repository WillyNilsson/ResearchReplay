module

public import Nilsson.AffineVertical
import Mathlib.Tactic.Abel

/-!
The kernel with J=0. Each of the m²+m independent coordinates on the
central generators has a full lift once the required mixed entries
on the horizontal generators are included.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

variable {m : ℕ}

theorem full_count (a b : Letter m) : count (full a b) = tangent a + tangent b := by
  simp [full,count_word,tangent]

theorem full_repeat (a : Letter m) : term (full a a) = 0 :=
  (ιMulti ℚ (m+2) (M := V m)).map_eq_zero_of_eq _
    (i := 0) (j := Fin.succ 0) rfl (Fin.succ_ne_zero _).symm

theorem central_missing (j : Fin m) (b : Letter m) (hb : tangent b = 1) :
    term (missing j (f j) b (h j)) ∈ nulls m := by
  have hn : b ≠ o := by rintro rfl; contradiction
  have he : dk j (term (missing j o b (f j))) = term (missing j (h j) b (f j)) := by
    apply central _ _ _ hn
    intro t; split <;> simp
  rw [swap_missing j (f j) b (h j),← he]
  exact (nulls _).neg_mem (null_K _ (term_mem (by rw [missing_count,hb]; simp [tangent])))

/-- The tangent shear relation holds for full lifts. Its additional
change of parameter is itself a central correction. -/
theorem full_shear (i s : Fin m) (his : i.val+1 = s.val) (b : Letter m)
    (hb : tangent b = 1) (hf : G i (e b) = e b) : term (full (h s) b) ∈ nulls m := by
  let v := term (full (f i) b)
  let w := term (full (h s) b)
  have he : exteriorPower.map (m+2) (G i) v =
      ιMulti ℚ (m+2) (word (e (f i)) (e b) (fun t => G i (e (u t)))) +
      exteriorPower.map (m+2) (G i) w := by
    unfold v w
    rw [term,term,map_apply_ιMulti,map_apply_ιMulti]
    apply one_change _ 0
    · change G i (e (f i)) = e (f i) + G i (e (h s))
      rw [G_f_next i s his, G_h]
    intro t
    refine Fin.cases (by simp) (fun k => ?_) t
    exact Fin.cases (by intro _; exact ⟨hf,hf.symm⟩) (fun _ _ => ⟨rfl,rfl⟩) k
  have hv : v - w ∈ filtration m 1 := by
    apply (filtration _ _).sub_mem
    · exact term_mem (by rw [full_count,hb]; simp [tangent])
    · exact term_mem (by rw [full_count,hb]; simp [tangent])
  have hy : dg i (v-w) = w + term (missing i (f i) b (h i)) := by
    rw [dg,LinearMap.sub_apply,LinearMap.id_apply,map_sub,he,change_u]
    unfold v
    abel
  have h := null_G i hv
  rw [hy] at h
  exact ((nulls _).add_mem_iff_left (central_missing i b hb)).mp h

def horizontal (i : Fin m) (b : Letter m) := onG i (term (full o b))
def vertical (i : Fin m) (b : Letter m) := onK i (term (full o b))

theorem vertical_boundary (i : Fin m) (b : Letter m) (hb : b ≠ o) :
    boundary (vertical i b) = term (full (h i) b) := by
  rw [vertical,boundary_K]
  exact central _ _ _ hb (by simp)

theorem horizontal_boundary (j l : Fin m) (hl : l.val ≤ j.val+1) :
    boundary (horizontal j (h l)) - term (full (f j) (h l)) ∈ nulls m := by
  have he : term (missing j o (h l) (h j)) ∈ nulls m := by
    by_cases h : l ≤ j
    · exact vertical_missing l j h
    · exact adjacent_missing j l (by omega)
  rw [horizontal,boundary_G,head_change j _ (G_h j l)]
  have hu := (nulls _).add_mem he (central_missing j (h l) rfl)
  rwa [add_right_comm, add_sub_cancel_right]

/-- Every vertical tangent on a central generator has a full lift.
Only the first vertical tangent contributes to the homology basis. -/
theorem vertical_null (i l : Fin m) : boundary (vertical i (h l)) ∈ nulls m := by
  rw [vertical_boundary _ _ (by simp)]
  by_cases h : i = l
  · subst i; rw [full_repeat]; exact (nulls _).zero_mem
  by_cases hi : i.val = 0
  · rw [swap_full]
    exact (nulls _).neg_mem (full_shear (prev l) l (by
      have e : (prev l).val = l.val-1 := rfl
      omega) _ rfl (G_h _ _))
  exact full_shear (prev i) i (by
    have e : (prev i).val = i.val-1 := rfl
    omega) _ rfl (G_h _ _)

/-- The free coefficient of fⱼ on kᵢ with the matching vertical
entry on gⱼ required by eq:mixedlate. -/
def mixed (i j : Fin m) : Chain m :=
  vertical i (f j) +
    if i.val = 0 ∨ i.val = j.val+1 then horizontal j (h i) else 0

theorem mixed_null (i j : Fin m) : boundary (mixed i j) ∈ nulls m := by
  rw [mixed,boundary_add,vertical_boundary _ _ (by simp)]
  split
  · next hi =>
    rw [swap_full,add_comm (-term _) _, ← sub_eq_add_neg]
    exact horizontal_boundary j i (by omega)
  · next hi =>
    rw [boundary_zero,add_zero]
    have e : (prev i).val = i.val-1 := rfl
    exact full_shear (prev i) i (by omega) _ rfl (G_f_other _ _ (by omega))

/-- The residue of the boundary on the fixed representative is removable
precisely when it is produced by a correction of projection zero. -/
def Lifts (A : Chain m) : Prop := ∃ X ∈ higher m, boundary (A+X) = 0

theorem lifts_iff (A : Chain m) : Lifts A ↔ boundary A ∈ nulls m := by
  constructor
  · rintro ⟨X,hX,e⟩
    rw [boundary_add, add_eq_zero_iff_eq_neg] at e
    rw [e]
    exact (nulls m).neg_mem ⟨X,hX,rfl⟩
  · intro h
    obtain ⟨X,hX,e⟩ := (nulls m).neg_mem h
    change boundary X = _ at e
    exact ⟨X,hX,by rw [boundary_add,e,add_neg_cancel]⟩

theorem Lifts.survives {A : Chain m} (h : Lifts A) (r : ℕ) : Survives r A :=
  survives_of_null A ((lifts_iff _).mp h) r

theorem Lifts.no_horizontal {A : Chain m} (h : Lifts A) (j k : Fin m) : J A j k = 0 :=
  (h.survives (depth j k+1)).horizontal j k (by omega)

theorem mixed_lifts (i j : Fin m) : Lifts (mixed i j) := (lifts_iff _).mpr (mixed_null i j)

theorem vertical_lifts (i j : Fin m) : Lifts (vertical i (h j)) :=
  (lifts_iff _).mpr (vertical_null i j)

end Nilsson.Affine
