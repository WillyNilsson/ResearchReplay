module

public import Nilsson.BitCubic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Explicit split normalization of the two-factor algebra. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def pairing (δ : k) (l : E →ₗ[k] k) (x y : k × E) :=
  δ * (x.1*y.1 - l (x.2*y.2))

theorem dual_vector (odd : (2 : k) ≠ 0) (δ : k)
    (l : E →ₗ[k] k) (c : E) (ho : l 1 = 0) (hc : l c = 0) (hs : l (c^2) = 1) :
    ∃ w : E, l w = -δ⁻¹ ∧ l (c*w) = 0 ∧ l (w*w) = 0 := by
  let v := c ^ 2 - l (c*c^2) • c
  have hv : l v = 1 := by simp [v,hs,hc]
  have hcv : l (c*v) = 0 := by
    unfold v
    rw [mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul,← pow_two c,hs,mul_one,sub_self]
  let u := v - (l (v*v)/2) • (1:E)
  have hu : l u = 1 := by simp [u,hv,ho]
  have hcu : l (c*u) = 0 := by
    unfold u
    rw [mul_sub,mul_smul_comm,mul_one,map_sub,hcv,map_smul,hc,smul_zero,sub_zero]
  have huu : l (u*u) = 0 := by
    unfold u
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,map_sub,
      map_smul,smul_eq_mul,ho,hv]
    field_simp
    ring
  refine ⟨(-δ⁻¹) • u,?_,?_,?_⟩
  · rw [map_smul,hu,smul_eq_mul,mul_one]
  · rw [mul_smul_comm,map_smul,hcu,smul_zero]
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,huu,smul_zero,smul_zero]

def frame (r : k) (c w : E) : Split.V k →ₗ[k] k × E where
  toFun x := (x.1.1 + r*x.2.1,(x.1.1-r*x.2.1) • c + x.1.2 • (1:E) + x.2.2 • w)
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add]
      ring
    simp only [Prod.fst_add,Prod.snd_add,mul_add,sub_smul,add_smul]
    abel
  map_smul' t x := by
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
      ring
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,
      smul_add,smul_smul]
    rw [mul_left_comm r t,mul_sub]

theorem frame_pairing (odd : (2 : k) ≠ 0) (δ : k) (nz : δ ≠ 0)
    (l : E →ₗ[k] k) (c w : E) (ho : l 1 = 0) (hc : l c = 0) (hs : l (c^2) = 1)
    (hw : l w = -δ⁻¹) (hcu : l (c*w) = 0) (hww : l (w*w) = 0) (x y : Split.V k) :
    pairing δ l (frame (2*δ)⁻¹ c w x) (frame (2*δ)⁻¹ c w y) = Split.pair x y := by
  have hs' : l (c*c) = 1 := (congrArg l (pow_two c).symm).trans hs
  have hwc : l (w*c) = 0 := by rw [mul_comm,hcu]
  simp only [pairing,frame,LinearMap.coe_mk,AddHom.coe_mk,mul_add,add_mul,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,map_add,map_smul,smul_eq_mul,ho,hc,hs',hw,hcu,hwc,hww,
    Split.pair]
  field_simp
  ring

variable [Finite E]

theorem split_model (d : finrank k E = 3) (odd : (2 : k) ≠ 0) (s : Labels k E) :
    ∃ (l : E →ₗ[k] k) (U : Split.V k ≃ₗ[k] k × E),
      l (s.2.val^2) = 1 ∧ ∀ x y, pairing (delta s) l (U x) (U y) = Split.pair x y := by
  obtain ⟨l,ho,hc,hs⟩ := functional d s
  obtain ⟨w,hw,hcu,hww⟩ := dual_vector odd (delta s) l _ ho hc hs
  let U := frame (2 * delta s)⁻¹ s.2.val w
  have he := frame_pairing odd (delta s) (delta_ne d s) l _ w ho hc hs hw hcu hww
  have hi : Function.Injective U := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    apply (Submodule.mem_bot k).mpr
    apply Split.perfect
    intro y
    have hh : pairing (delta s) l (U x) (U y) = Split.pair x y := he x y
    rw [LinearMap.mem_ker.mp hx] at hh
    simpa [pairing] using hh.symm
  have hd : finrank k (Split.V k) = finrank k (k × E) := by
    simp [Split.V,finrank_prod,d]
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  exact ⟨l,LinearEquiv.ofBijective U ⟨hi,hsur⟩,hs,he⟩

end Nilsson.Bit
end
