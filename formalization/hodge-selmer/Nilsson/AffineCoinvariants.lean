module

public import Nilsson.AffineSquare
import Mathlib.Tactic.Ring

/-!
The quotient by all tangent-shear differences on the exterior square.
The only surviving coordinates are the horizontal skew block and the
mixed coordinates of the paper.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

open Module exteriorPower

variable {m : ℕ}

def tangentAction (l : Axis m) : N m →ₗ[ℝ] N m where
  toFun := fun x => x + shear l x
  map_add' := by
    intro x y
    have e : shear l (x+y) = shear l x + shear l y := by
      funext a
      cases l <;> cases a <;> simp [shear]; split <;> simp
    rw [e,add_add_add_comm]
  map_smul' := by
    intro c x
    have e : shear l (c • x) = c • shear l x := by
      funext a
      cases l <;> cases a <;> simp [shear]
    rw [e,smul_add]; rfl

theorem action_g (l : Axis m) (x : N m) (j : Fin m) :
    tangentAction l x (g j) = x (g j) := by
  change x (g j) + shear _ _ _ = _
  rw [shear_g,add_zero]

theorem action_kg (i s : Fin m) (x : N m) :
    tangentAction (g i) x (k s) =
      x (k s) + (if i.val+1 = s.val then x (g i) else 0) := rfl

theorem action_k (i : Fin m) (x : N m) : tangentAction (k i) x = x := by
  funext t
  change x t + shear _ _ _ = _
  rw [shear_k,add_zero]

theorem action_step (i s : Fin m) (his : i.val+1 = s.val) :
    tangentAction (g i) (axis (g i)) = axis (g i) + axis (k s) := by
  funext t
  rcases t with j|j
  · rw [action_g,Pi.add_apply,axis_apply (k s),ite_eq_right (by simp [k]),add_zero]
  have e : i.val+1 = j.val ↔ j = s := by omega
  rw [action_kg,Pi.add_apply]
  simp [k,g,e]

theorem action_fixed (i : Fin m) (a : Axis m) (ha : a ≠ g i) :
    tangentAction (g i) (axis a) = axis a := by
  funext t
  rcases t with j|j
  · exact action_g _ _ _
  rw [action_kg,axis_apply _ (g i),ite_eq_right (Ne.symm ha),ite_self,add_zero]

def relations2 (m : ℕ) : Submodule ℝ (Square m) :=
  Submodule.span ℝ {x | ∃ l : Axis m, ∃ y : Square m,
    exteriorPower.map 2 (tangentAction l) y - y = x}

theorem vertical_relation (i s : Fin m) (his : i.val + 1 = s.val) (a : Axis m)
    (ha : a ≠ g i) : tile (k s) a ∈ relations2 m := by
  apply Submodule.subset_span
  refine ⟨g i,tile (g i) a,?_⟩
  rw [tile,plane_map,action_step i s his,action_fixed i a ha,plane_add,add_sub_cancel_left]
  rfl

theorem horizontal_test (j t : Fin m) (x : Square m) (hx : x ∈ relations2 m) :
    test2 (g j) (g t) x = 0 := by
  suffices relations2 m ≤ LinearMap.ker (test2 (g j) (g t)) from this hx
  rw [relations2,Submodule.span_le]
  rintro _ ⟨l,y,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero]
  suffices (test2 (g j) (g t)).comp (exteriorPower.map 2 (tangentAction l)) =
      test2 (g j) (g t) from DFunLike.congr_fun this y
  apply LinearMap.ext_on (tile_span m)
  rintro _ ⟨a,b,rfl⟩
  rw [LinearMap.comp_apply,tile,plane_map,test2_plane,test2_plane]
  simp only [action_g]

theorem mixed_square_test (j s : Fin m) (hs : s.val = 0 ∨ s.val = j.val+1)
    (x : Square m) (hx : x ∈ relations2 m) : test2 (g j) (k s) x = 0 := by
  suffices relations2 m ≤ LinearMap.ker (test2 (g j) (k s)) from this hx
  rw [relations2,Submodule.span_le]
  rintro _ ⟨l,y,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero]
  suffices (test2 (g j) (k s)).comp (exteriorPower.map 2 (tangentAction l)) =
      test2 (g j) (k s) from DFunLike.congr_fun this y
  apply LinearMap.ext_on (tile_span m)
  rintro _ ⟨a,b,rfl⟩
  rw [LinearMap.comp_apply,tile,plane_map,test2_plane,test2_plane]
  rcases l with i|i
  · rw [action_g,action_g,action_kg,action_kg]
    split
    · have h : i = j := by omega
      rw [h]; ring
    simp
  rw [action_k,action_k]

theorem dropped_relation (j s : Fin m) (hs : ¬(s.val = 0 ∨ s.val = j.val+1)) :
    tile (g j) (k s) ∈ relations2 m := by
  let i : Fin m := ⟨s.val-1,by omega⟩
  rw [tile_swap]
  apply (relations2 _).neg_mem
  apply vertical_relation i s (by dsimp [i]; omega)
  simp [g,i,Fin.ext_iff]
  omega

theorem double_vertical (s t : Fin m) : tile (k s) (k t) ∈ relations2 m := by
  have he (i j : Fin m) (hi : 0 < i.val) : tile (k i) (k j) ∈ relations2 m :=
    vertical_relation ⟨i.val-1,by omega⟩ i (by simp; omega) (k j) (by simp [g,k])
  by_cases hs : 0 < s.val
  · exact he _ _ hs
  by_cases ht : 0 < t.val
  · rw [tile_swap]
    exact (relations2 _).neg_mem (he _ _ ht)
  rw [show s = t by omega,tile_self]
  exact (relations2 _).zero_mem

theorem square_iff (x : Square m) : x ∈ relations2 m ↔
    (∀ j t, test2 (g j) (g t) x = 0) ∧ (∀ j s : Fin m,
      s.val = 0 ∨ s.val = j.val+1 → test2 (g j) (k s) x = 0) := by
  refine ⟨fun h => ⟨fun j t => horizontal_test j t _ h,
    fun j s hs => mixed_square_test j s hs _ h⟩,?_⟩
  rintro ⟨hh,hm⟩
  have he (j s : Fin m) : test2 (g j) (k s) x • tile (g j) (k s) ∈ relations2 m := by
    by_cases h : s.val = 0 ∨ s.val = j.val+1
    · rw [hm j s h,zero_smul]; exact (relations2 _).zero_mem
    exact (relations2 _).smul_mem _ (dropped_relation _ _ h)
  have ht : x + x ∈ relations2 m := by
    rw [← square_reconstruct]
    apply (relations2 _).sum_mem
    intro a _
    apply (relations2 _).sum_mem
    intro b _
    rcases a with j|j <;> rcases b with t|t
    · rw [hh,zero_smul]; exact (relations2 _).zero_mem
    · exact he j t
    · rw [test2_swap,tile_swap]
      exact (neg_smul_neg (test2 (g t) (k j) x) (tile (g t) (k j))).symm ▸ he t j
    exact (relations2 _).smul_mem _ (double_vertical _ _)
  rw [← two_smul ℝ x] at ht
  have e := (relations2 _).smul_mem ((2 : ℝ)⁻¹) ht
  rwa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at e

end Nilsson.Affine
