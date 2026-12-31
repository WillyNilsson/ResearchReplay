module

public import Nilsson.WaveTurn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! The opposite operator, its action on primitive strings and the
weight-one commutator identity. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem coeff_succ (m i : ℕ) (hi : i < m) :
    -coeff m (i+1) = ((i:ℝ)+1)*(m-i) * coeff m i := by
  let k := m-(i+1)
  have he : m-i = k+1 := by omega
  have hn : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hk : (m:ℝ)-i = (k:ℝ)+1 := by
    rw [← Nat.cast_sub hi.le, he, Nat.cast_add, Nat.cast_one]
  unfold coeff
  rw [hk, he, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  change -((-1:ℝ)^i * -1 * ((↑((i+1)*i.factorial)):ℝ) / k.factorial) = _
  push_cast
  field_simp

structure Step (X : Axis V) (D : End ℝ V) : Prop where
  lower : ∀ k x, x ∈ X.G k → D x ∈ X.G (k-1)
  comm : Commute D X.E

namespace Rotation
variable {X : Axis V} (R : Rotation X)

def conjugate (T : End ℝ V) : End ℝ V := R.w.symm.toLinearMap ∘ₗ T ∘ₗ R.w.toLinearMap
def F : End ℝ V := -R.conjugate X.E

theorem turn_conj (T : End ℝ V) (x : V) :
    R.w (R.conjugate T x) = T (R.w x) := R.w.apply_symm_apply _

theorem turn_F (x : V) : R.w (R.F x) = -X.E (R.w x) := by
  rw [F,LinearMap.neg_apply,map_neg,turn_conj]

theorem reflect {k : ℤ} {x : V} (hx : x ∈ X.G k) : R.w x ∈ X.G (-k) := by
  refine X.stable_top.strings (fun a z => R.w z ∈ X.G (-a)) (by simp)
    (fun a u v hu hv => by rw [map_add]; exact add_mem hu hv) ?_ (Submodule.mem_top) hx
  intro m i hi u _ hu
  rw [R.rule m i hi u hu, show -((m:ℤ)-2*i) = m - 2*↑(m-i:ℕ) by omega]
  exact Submodule.smul_mem _ _ (X.grade_pow hu.1 _)

theorem reflect_inv {k : ℤ} {x : V} (hx : x ∈ X.G k) : R.w.symm x ∈ X.G (-k) := by
  refine X.stable_top.strings (fun a z => R.w.symm z ∈ X.G (-a)) (by simp)
    (fun a u v hu hv => by rw [map_add]; exact add_mem hu hv) ?_ (Submodule.mem_top) hx
  intro m i hi u _ hu
  have he := congrArg R.w.symm (R.rule m (m-i) (by omega) u hu)
  rw [R.w.symm_apply_apply, Nat.sub_sub_self hi, map_smul] at he
  rw [show -((m:ℤ)-2*i) = m - 2*↑(m-i:ℕ) by omega]
  apply (Submodule.smul_mem_iff _ (coeff_ne m (m-i))).mp
  rw [← he]
  exact X.grade_pow hu.1 _

theorem F_zero {m : ℕ} {x : V} (hx : x ∈ X.prim m) : R.F x = 0 := by
  apply R.w.injective
  have h := R.rule m 0 (Nat.zero_le _) x hx
  rw [pow_zero, one_apply_eq_self, Nat.sub_zero] at h
  have hz : (X.E^(m+1)) x = 0 := hx.2
  rw [turn_F,h,map_smul,← step_pow,hz,smul_zero,neg_zero,map_zero]

theorem F_succ {m : ℕ} {x : V} (hx : x ∈ X.prim m) (i : ℕ) (hi : i ≤ m) :
    R.F ((X.E^(i+1)) x) = (((i:ℝ)+1)*(m-i)) • (X.E^i) x := by
  rcases hi.eq_or_lt with rfl | hi
  · have hz : (X.E^(i+1)) x = 0 := hx.2
    rw [hz,map_zero,sub_self,mul_zero,zero_smul]
  apply R.w.injective
  rw [turn_F,R.rule m (i+1) hi x hx,map_smul,map_smul,
    R.rule m i hi.le x hx,← step_pow,show m-(i+1)+1 = m-i by omega,
    ← neg_smul,coeff_succ m i hi, smul_smul]

theorem weight {k : ℤ} {x : V} (hx : x ∈ X.G k) :
    R.F (X.E x) - X.E (R.F x) = (k:ℝ) • x := by
  refine X.stable_top.strings
    (fun a z => R.F (X.E z) - X.E (R.F z) = (a:ℝ) • z) (by simp) ?_ ?_ Submodule.mem_top hx
  · intro a u v hu hv
    simp only [map_add,smul_add,add_sub_add_comm,hu,hv]
  · intro m i hi u _ hu
    rw [← step_pow,R.F_succ hu i hi]
    cases i with
    | zero => simp [R.F_zero hu]
    | succ i =>
      rw [R.F_succ hu i (by omega),map_smul,← step_pow]
      push_cast
      module

theorem standard {D : End ℝ V} (hd : Step X D) :
    X.E * (R.F * D - D * R.F) - (R.F * D - D * R.F) * X.E = D := by
  have he : X.E * (R.F * D - D * R.F) - (R.F * D - D * R.F) * X.E =
      D * (R.F * X.E - X.E * R.F) - (R.F * X.E - X.E * R.F) * D := by
    simp only [mul_sub, sub_mul, mul_assoc]
    rw [hd.comm.eq, ← mul_assoc X.E D, ← hd.comm.eq, mul_assoc]
    abel
  rw [he]
  apply LinearMap.ext
  intro u
  refine X.grade_induction (P := fun x => (D * (R.F * X.E - X.E * R.F) -
    (R.F * X.E - X.E * R.F) * D) x = D x) u ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [map_add, hx, hy, map_add]
  intro k x hx
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,R.weight hx,R.weight (hd.lower k x hx),map_smul]
  push_cast
  module

end Rotation
end Nilsson.Wave

