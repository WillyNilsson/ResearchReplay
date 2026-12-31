module

public import Nilsson.AffineWitness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The actual exterior square of the real tangent representation. The
coordinate reconstruction sums over ordered pairs and so gives 2x.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

open Module exteriorPower

variable {m : ℕ}

abbrev N (m : ℕ) := Tangent ℝ m
abbrev Square (m : ℕ) := ⋀[ℝ]^2 (N m)
def axis (a : Axis m) : N m := Pi.single a 1
def plane (x y : N m) : Square m := ιMulti ℝ 2 ![x,y]
def tile (a b : Axis m) := plane (axis a) (axis b)
def test2 (a b : Axis m) : Dual ℝ (Square m) :=
  alternatingMapToDual ℝ (N m) 2 ![LinearMap.proj a,LinearMap.proj b]

@[simp] theorem axis_apply (a b : Axis m) : axis a b = if b = a then 1 else 0 := by
  simp [axis,Pi.single_apply]

theorem test2_plane (a b : Axis m) (x y : N m) :
    test2 a b (plane x y) = x a * y b - x b * y a := by
  rw [test2,plane,alternatingMapToDual_apply_ιMulti,Matrix.det_fin_two]
  rfl

theorem plane_swap (x y : N m) : plane x y = -plane y x := by
  have he : ![x,y] = ![y,x] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext j
    fin_cases j <;> simp
  rw [plane,plane,he,(ιMulti ℝ 2 (M := N m)).map_swap _ (show (0 : Fin 2) ≠ 1 by decide)]

theorem plane_add (x y z : N m) : plane (x+y) z = plane x z + plane y z := by
  have he (v : N m) : ![v,z] = Function.update ![x,z] 0 v := by
    funext j
    fin_cases j <;> simp
  rw [plane,plane,plane,he (x+y), (ιMulti ℝ 2 (M := N m)).map_update_add,← he,← he]

theorem plane_smul (c : ℝ) (x y : N m) : plane (c • x) y = c • plane x y := by
  have he (v : N m) : ![v,y] = Function.update ![x,y] 0 v := by
    funext j
    fin_cases j <;> simp
  rw [plane,plane,he (c • x), (ιMulti ℝ 2 (M := N m)).map_update_smul,← he]

theorem tile_swap (a b : Axis m) : tile a b = -tile b a := plane_swap _ _

@[simp] theorem tile_self (a : Axis m) : tile a a = 0 :=
  (ιMulti ℝ 2 (M := N m)).map_eq_zero_of_eq _
    (i := 0) (j := 1) rfl (by decide)

theorem plane_map (L : N m →ₗ[ℝ] N m) (x y : N m) :
    exteriorPower.map 2 L (plane x y) = plane (L x) (L y) := by
  rw [plane,plane,map_apply_ιMulti]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem tile_span (m : ℕ) :
    Submodule.span ℝ {x | ∃ a b : Axis m, tile a b = x} = ⊤ := by
  have he : Submodule.span ℝ (Set.range (axis (m := m))) = ⊤ := by
    have e : (axis (m := m)) = (Pi.basisFun ℝ (Axis m) : Axis m → N m) := by
      funext a
      simp [Pi.basisFun_apply,axis]
    rw [e,Basis.span_eq]
  apply top_unique
  rw [← ιMulti_span_of_span ℝ 2 _ he,Submodule.span_le]
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨a,ha⟩ := hv (Set.mem_range_self 0)
  obtain ⟨b,hb⟩ := hv (Set.mem_range_self 1)
  apply Submodule.subset_span
  refine ⟨a,b,?_⟩
  rw [tile,plane,ha,hb]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem test2_swap (x : Square m) (a b : Axis m) : test2 a b x = -test2 b a x := by
  have hx : x ∈ Submodule.span ℝ {z | ∃ i j : Axis m, tile i j = z} := by rw [tile_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,rfl⟩ := hx
    rw [tile,test2_plane,test2_plane]
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,neg_add]
  | smul a x _ hx => rw [map_smul,map_smul,hx,smul_neg]

theorem square_reconstruct (x : Square m) :
    ∑ a : Axis m, ∑ b : Axis m, test2 a b x • tile a b = x + x := by
  have hx : x ∈ Submodule.span ℝ {z | ∃ i j : Axis m, tile i j = z} := by rw [tile_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,j,rfl⟩ := hx
    have e (a b : Axis m) :
        test2 a b (tile i j) • tile a b =
          (if b = j then if a = i then tile a b else 0 else 0) -
          (if b = i then if a = j then tile a b else 0 else 0) := by
      rw [tile,test2_plane]
      simp only [axis_apply]
      split_ifs <;> simp [tile] <;> exact neg_one_smul ℝ (plane (axis a) (axis b))
    simp only [e,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [tile_swap j i,sub_neg_eq_add]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add,add_smul,Finset.sum_add_distrib,hx,hy]
    exact add_add_add_comm _ _ _ _
  | smul a x _ hx =>
    simp only [map_smul,smul_assoc,← Finset.smul_sum]
    rw [hx,smul_add]

end Nilsson.Affine
