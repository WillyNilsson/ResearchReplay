module

public import Nilsson.TargetModel

/-!
Cyclic characters, their extension from a generator and explicit
identifications of the torsion in a larger cyclic target.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Symplectic

open scoped Classical

variable {G H C : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C]

section

variable {m : ℕ}

def cyclic (x : C) (h : m • x = 0) : ZMod m →+ C :=
  ZMod.lift m ⟨AddMonoidHom.mk' (fun a : ℤ => a • x) (fun a b => add_smul a b x),
    by change (m : ℤ) • x = 0; rw [natCast_zsmul,h]⟩

theorem cyclic_nat (x : C) (h : m • x = 0) (k : ℕ) :
    cyclic x h (k : ZMod m) = k • x := by
  rw [← Int.cast_natCast,cyclic,ZMod.lift_coe]
  exact natCast_zsmul x k

theorem cyclic_one (x : C) (h : m • x = 0) : cyclic x h 1 = x := by
  simpa only [Nat.cast_one,one_smul] using cyclic_nat x h 1

theorem cyclic_val [NeZero m] (x : C) (h : m • x = 0) (a : ZMod m) :
    cyclic x h a = a.val • x := by
  simpa only [ZMod.natCast_zmod_val] using cyclic_nat x h a.val

theorem cyclic_injective [NeZero m] (x : C) (h : m • x = 0) (ho : addOrderOf x = m) :
    Function.Injective (cyclic x h) := by
  intro a b hab
  have he : cyclic x h (a-b) = 0 := by rw [map_sub,hab,sub_self]
  rw [cyclic_val,← addOrderOf_dvd_iff_nsmul_eq_zero,ho,← ZMod.natCast_eq_zero_iff,
    ZMod.natCast_zmod_val,sub_eq_zero] at he
  exact he

theorem hom_val [NeZero m] (f : ZMod m →+ C) (x : ZMod m) :
    f x = x.val • f 1 := by rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

theorem hom_ext [NeZero m] (f g : ZMod m →+ C) (h : f 1 = g 1) : f = g := by
  exact AddMonoidHom.ext fun x => by rw [hom_val f x,hom_val g x,h]

theorem std (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n) :
    ∃ f : ZMod m →+ ZMod n, Function.Injective f ∧
      ∀ x : ZMod n, m • x = 0 → ∃ t, f t = x := by
  obtain ⟨k,rfl⟩ := h
  have hk : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (m*k)))
  let z : ZMod (m*k) := k
  have hz : m • z = 0 := by
    rw [nsmul_eq_mul,← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  refine ⟨cyclic z hz,cyclic_injective _ _ ?_,fun x hx => ?_⟩
  · have hu := addOrderOf_nsmul_eq_zero z
    rw [nsmul_eq_mul,← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at hu
    exact Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
      (Nat.dvd_of_mul_dvd_mul_right hk hu)
  have he : m * k ∣ m * x.val := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul,hx]
  obtain ⟨a,ha⟩ := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos m) he
  refine ⟨a,?_⟩
  rw [cyclic_nat,nsmul_eq_mul,← Nat.cast_mul,mul_comm a k,← ha,ZMod.natCast_zmod_val]

end

end Nilsson.Symplectic
