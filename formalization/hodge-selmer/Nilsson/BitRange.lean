module

public import Nilsson.BitLabels
import Mathlib.Tactic.Ring

/-! Cayley-Hamilton makes the complement to the simple eigenline
a module over the cubic field. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module Polynomial
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

theorem restrict_eval {V : Type*} [AddCommGroup V] [Module k V] (T : Module.End k V)
    (W : Submodule k V) (h : ∀ x ∈ W, T x ∈ W) (p : k[X]) (v : W) :
    ((aeval (T.restrict h) p) v : V) = (aeval T p) (v : V) := by
  have hp (n : ℕ) : (((T.restrict h)^n) v : V) = (T^n) (v : V) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact congrArg T ih
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,Submodule.coe_add,hp,hq]
  | monomial n a =>
    rw [aeval_monomial,aeval_monomial,← Algebra.smul_def,← Algebra.smul_def]
    exact congrArg (a • ·) (hp n)

variable [Finite E] (d : finrank k E = 3) (s : Labels k E)
    (T : Module.End k (Split.V k)) (ht : T.charpoly = poly s)

include d ht

theorem nonscalar : ∃ v, T v - s.1 • v ≠ 0 := by
  by_contra! h
  have he : T = (0 : Module.End k (Split.V k)) - (-s.1) • 1 := by
    apply LinearMap.ext
    intro x
    change T x = 0 - (-s.1) • x
    rw [neg_smul,zero_sub,neg_neg]
    exact sub_eq_zero.mp (h x)
  have hn := delta_ne d s
  rw [← derivative s,← ht,he,LinearMap.charpoly_sub_smul,LinearMap.charpoly_zero] at hn
  have hd : finrank k (Split.V k) = 4 := by simp [Split.V,finrank_prod]
  simp [hd,Polynomial.derivative_pow] at hn

omit [Finite E] d ht in
theorem field_block {V : Type*} [AddCommGroup V] [Module k V]
    (T : Module.End k V) (p : PowerBasis k E)
    (w : V) (hw : w ≠ 0) (he : aeval T (minpoly k p.gen) = 0) :
    ∃ L : E →ₗ[k] V, Function.Injective L ∧ ∀ x, T (L x) = L (p.gen*x) := by
  let ψ := p.lift _ he
  let L : E →ₗ[k] V := {
    toFun x := ψ x w
    map_add' x y := by rw [map_add,LinearMap.add_apply]
    map_smul' t x := by rw [map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  refine ⟨L,?_,fun x => ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    apply (Submodule.mem_bot k).mpr
    have hz : ψ x w = 0 := LinearMap.mem_ker.mp hx
    by_contra hn
    apply hw
    calc
      w = ψ (x⁻¹*x) w := by rw [inv_mul_cancel₀ hn,map_one]; rfl
      _ = 0 := by rw [map_mul,mul_apply_eq_comp,hz,map_zero]
  change T (ψ x w) = ψ (p.gen*x) w
  rw [map_mul,mul_apply_eq_comp,show ψ p.gen = T from p.lift_gen _ he]

omit [Finite E] d ht in
theorem field_range {V : Type*} [AddCommGroup V] [Module k V]
    (T : Module.End k V) (p : PowerBasis k E) (t : k)
    (nonscalar : ∃ v, T v - t • v ≠ 0)
    (he : aeval T (minpoly k p.gen) * (T - algebraMap k (Module.End k V) t) = 0) :
    ∃ L : E →ₗ[k] V, Function.Injective L ∧ ∀ x, T (L x) = L (p.gen*x) := by
  let D := T - algebraMap k (Module.End k V) t
  let W := LinearMap.range D
  have hD (x : V) : D x = T x - t • x := by
    unfold D
    rw [LinearMap.sub_apply,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
      one_apply_eq_self]
  have h (x : V) (hx : x ∈ W) : T x ∈ W := by
    obtain ⟨y,rfl⟩ := hx
    refine ⟨T y,?_⟩
    rw [hD,hD,map_sub,map_smul]
  obtain ⟨v,hv⟩ := nonscalar
  let w : W := ⟨D v,LinearMap.mem_range_self _ _⟩
  have hw : w ≠ 0 := fun h0 => hv ((hD v).symm.trans (congrArg Subtype.val h0))
  have hz : aeval (T.restrict h) (minpoly k p.gen) = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [restrict_eval]
    obtain ⟨y,hy⟩ := x.property
    rw [← hy]
    exact DFunLike.congr_fun he y
  obtain ⟨L,hl,hT⟩ := field_block (T.restrict h) p w hw hz
  exact ⟨W.subtype.comp L,Subtype.val_injective.comp hl,fun x => congrArg Subtype.val (hT x)⟩

theorem cubic_action :
    ∃ L : E →ₗ[k] Split.V k, Function.Injective L ∧ ∀ x, T (L x) = L (s.2.val*x) := by
  obtain ⟨p,hp⟩ := basis_exists d s
  rw [← hp]
  apply field_range T p s.1 (nonscalar d s T ht)
  have hh := LinearMap.aeval_self_charpoly T
  rw [ht,poly,mul_comm,map_mul,map_sub,aeval_X,aeval_C] at hh
  rw [hp]
  exact hh

end Nilsson.Bit
end
