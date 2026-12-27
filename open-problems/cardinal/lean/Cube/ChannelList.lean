import Cube.Frame

/-! A channel list and a uniform bound for all its subset sums. -/

namespace Cube.Rounding

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

def length (x : Grid ι) : ℕ := ∑ i, (x i).natAbs

@[simp] theorem length_zero : length (0 : Grid ι) = 0 := by simp [length]

theorem length_add (x y : Grid ι) : length (x+y) ≤ length x + length y := by
  simp only [length, Pi.add_apply, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => Int.natAbs_add_le _ _

theorem length_half (x : Grid ι) : 2 * length (half x) ≤ length x + Fintype.card ι := by
  change 2 * ∑ i, (x i / 2).natAbs ≤ (∑ i, (x i).natAbs) + Fintype.card ι
  have hn : Fintype.card ι = ∑ _ : ι, (1 : ℕ) := by simp
  rw [hn, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by omega

theorem length_eq (x : Grid ι) : ∃ w : Grid ι, IntSign w ∧ (length x : ℤ) = w ⬝ᵥ x := by
  let w : Grid ι := fun i => if 0 ≤ x i then 1 else -1
  refine ⟨w, ?_, ?_⟩
  · intro i
    unfold w
    split <;> norm_num
  · rw [length, Nat.cast_sum]
    exact sum_congr rfl fun i _ => by
      by_cases h : 0 ≤ x i
      · simp [w, h, abs_of_nonneg h]
      · simp [w, h, abs_of_neg (not_le.mp h)]

def variation (w : Grid ι) (D : List (Grid ι)) : ℤ :=
  (D.map fun x => |w ⬝ᵥ x|).sum

theorem dot_sum_le (w : Grid ι) (D : List (Grid ι)) :
    w ⬝ᵥ D.sum ≤ variation w D := by
  induction D with
  | nil => simp [variation]
  | cons a D ih =>
    rw [List.sum_cons, dotProduct_add]
    exact add_le_add (le_abs_self _) ih

theorem variation_mono (w : Grid ι) {s D : List (Grid ι)} (h : s.Subperm D) :
    variation w s ≤ variation w D := by
  obtain ⟨t, hp, hs⟩ := h
  unfold variation
  rw [← (hp.map (fun x => |w ⬝ᵥ x|)).sum_eq]
  refine (hs.map _).sum_le_sum ?_
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

variable [DecidableEq ι]

def axes (ι : Type*) [Fintype ι] [DecidableEq ι] : List (Grid ι) :=
  univ.toList.map axis

def directions (ι : Type*) [Fintype ι] [DecidableEq ι] : List (Grid ι) :=
  axes ι ++ (axes ι ++ univ.toList.map binary)

theorem axes_mem (i : ι) : axis i ∈ axes ι :=
  List.mem_map.mpr ⟨i, mem_toList.mpr (mem_univ _), rfl⟩

theorem has_axes (ι : Type*) [Fintype ι] [DecidableEq ι] : HasAxes (directions ι) := by
  intro i
  unfold directions
  refine ⟨List.mem_append_left _ (axes_mem i), fun j => ?_⟩
  rw [List.erase_append_left _ (axes_mem i)]
  exact List.mem_append_right _ (List.mem_append_left _ (axes_mem j))

theorem has_signs (ι : Type*) [Fintype ι] [DecidableEq ι] : HasSigns (directions ι) := by
  intro s hs
  obtain ⟨b, hb⟩ := signs_binary s hs
  exact ⟨_, List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.mpr ⟨b, mem_toList.mpr (mem_univ _), rfl⟩)), hb⟩

theorem variation_directions (w : Grid ι) (hw : IntSign w) (r : ℕ)
    (hr : (2 ^ Fintype.card ι)^2 ≤ Fintype.card ι * r^2) :
    variation w (directions ι) ≤ (Fintype.card ι : ℤ) * (r + 2 : ℤ) := by
  have ha : variation w (axes ι) = Fintype.card ι := by
    have hw' (i : ι) : |w i| = 1 := hw i
    simp [variation, axes, List.map_map, Function.comp_def,
      axis, dotProduct_single, hw']
  change variation w _ ≤ _
  simp only [variation, directions, List.map_append, List.sum_append] at *
  rw [ha, List.map_map, sum_map_toList]
  simp only [Function.comp_def]
  linarith [frame_bound w hw r hr]

theorem length_subperm {s : List (Grid ι)} (hs : s.Subperm (directions ι)) (r : ℕ)
    (hr : (2 ^ Fintype.card ι)^2 ≤ Fintype.card ι * r^2) :
    length s.sum ≤ Fintype.card ι * (r + 2) := by
  obtain ⟨w, hw, he⟩ := length_eq s.sum
  have hu := (dot_sum_le w s).trans
    ((variation_mono w hs).trans (variation_directions w hw r hr))
  rw [← he] at hu
  exact_mod_cast hu

end
end Cube.Rounding
