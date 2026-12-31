module

public import Nilsson.QuadraticBias

/-!
Top binary tensors of repeated differences retain a symmetric
bilinear contraction after arbitrary prefixes have been frozen.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Digits

open Module Finset
open scoped Classical fwdDiff

variable {E : Type} [AddCommGroup E] [Module (ZMod 2) E] {k : ℕ}

def IsCube (T : BinaryTensor E k) : Prop :=
  ∃ (F : E → ℤ) (m : ℕ), ∀ v y,
    (↑(cube (Δ_[y] F) (k+1) v 0) : ZMod (2^(m+1))) =
      ↑((2^m : ℕ) * (T v y).val)

def front (T : BinaryTensor E (k+1)) (x : E) : BinaryTensor E k :=
  MultilinearMap.mk' (fun v => T (Fin.cons x v)) (by
    intro v i a b
    simp only [Fin.cons_update,T.map_update_add]) (by
    intro v i c a
    simp only [Fin.cons_update,T.map_update_smul,RingHom.id_apply])

theorem front_apply (T : BinaryTensor E (k+1)) (x : E) (v : Fin (k+1) → E) :
    front T x v = T (Fin.cons x v) := rfl

omit [Module (ZMod 2) E] in
theorem cube_comm (F : E → ℤ) (x y : E) : Δ_[x] (Δ_[y] F) = Δ_[y] (Δ_[x] F) := by
  funext s
  simp only [fwdDiff,add_right_comm s x y]
  omega

theorem IsCube.front {T : BinaryTensor E (k+1)} (h : IsCube T) (x : E) :
    IsCube (Digits.front T x) := by
  obtain ⟨F,m,hF⟩ := h
  refine ⟨Δ_[x] F,m,fun v y => ?_⟩
  rw [front_apply,← hF,cube_succ (n := k+1),Fin.cons_zero,Fin.tail_cons,cube_comm F]

theorem bitInj (m : ℕ) : Function.Injective
    (fun x : ZMod 2 => (↑((2^m : ℕ) * x.val) : ZMod (2^(m+1)))) := by
  intro x y he
  have hx (a : ZMod 2) : 2^m * a.val < 2^(m+1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left a.val_lt (by positivity)
  have he' := congrArg ZMod.val he
  change (↑((2^m : ℕ) * x.val) : ZMod (2^(m+1))).val =
    (↑((2^m : ℕ) * y.val) : ZMod (2^(m+1))).val at he'
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (hx x),Nat.mod_eq_of_lt (hx y)] at he'
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by positivity) he')

theorem IsCube.symm {T : BinaryTensor E (k+1)} (h : IsCube T) (x y : E) :
    T (Fin.cons x (fun _ => y)) = T (Fin.cons y (fun _ => x)) := by
  obtain ⟨F,m,hF⟩ := h
  apply LinearMap.ext
  intro z
  apply bitInj m
  simp only [← hF,cube_succ (n := k+1),Fin.cons_zero,Fin.tail_cons,
    cube_constant,repeat_difference]
  rw [cube_comm (Δ_[z] F)]

abbrev BinaryDual (E : Type) [AddCommGroup E] [Module (ZMod 2) E] := E →ₗ[ZMod 2] ZMod 2

def row (T : BinaryTensor E (k+1)) (x : E) : E →ₗ[ZMod 2] BinaryDual E :=
  T.toLinearMap ((fun _ => x) : Fin (k+2) → E) 0

theorem row_apply (T : BinaryTensor E (k+1)) (x y : E) :
    row T x y = T (Fin.cons y (fun _ => x)) := by
  rw [row,MultilinearMap.toLinearMap_apply]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp

theorem row_symm {T : BinaryTensor E (k+1)} (h : IsCube T) (x y : E) :
    row T x y = row T y x := by rw [row_apply,row_apply,h.symm]

def rows {T : BinaryTensor E (k+1)} (h : IsCube T) :
    E →ₗ[ZMod 2] E →ₗ[ZMod 2] BinaryDual E where
  toFun := row T
  map_add' x y := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.add_apply,row_symm h _ z,map_add,row_symm h z x,row_symm h z y]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.smul_apply,RingHom.id_apply,row_symm h _ z,map_smul,row_symm h z x]

theorem rows_symm {T : BinaryTensor E (k+1)} (h : IsCube T) (x y : E) :
    rows h x y = rows h y x := row_symm h x y

theorem rows_slice {T : BinaryTensor E (k+1)} (h : IsCube T) (x y : E) :
    front T x (fun _ => y) = rows h x y := by
  change T (Fin.cons x (fun _ => y)) = row T x y
  rw [row_apply,h.symm]

theorem rows_diagonal {T : BinaryTensor E (k+1)} (h : IsCube T) (x : E) :
    rows h x x = T (fun _ => x) := by
  rw [← rows_slice,front_apply]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

end Nilsson.Digits
