module

public import Nilsson.RankOneSampleTransfer
import Mathlib.Tactic.Linarith

/-! Walsh cancellation on affine fibers. A character is constant
precisely when its test lies in the span of the constraint rows. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Binary
open Module LinearMap Finset
open scoped Classical

variable {V W Ω : Type*}
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup W] [Module F W] [Fintype Ω]

variable (L : V →ₗ[F] W) (b : W) (t : Dual F V)

omit [Finite V] in
theorem outside_iff : t ∉ range L.dualMap ↔ ∃ z, L z = 0 ∧ t z ≠ 0 := by
  rw [range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
  simp only [mem_ker,not_forall,exists_prop]

omit [Finite V] in
def translateFiber (z : V) (hz : L z = 0) : {v // L v = b} ≃ {v // L v = b} where
  toFun v := ⟨v.val + z,by rw [map_add,v.property,hz,add_zero]⟩
  invFun v := ⟨v.val - z,by rw [map_sub,v.property,hz,sub_zero]⟩
  left_inv v := Subtype.ext (add_sub_cancel_right _ _)
  right_inv v := Subtype.ext (sub_add_cancel _ _)

/-- Weights may have collisions, and only their push to the raw affine
fiber needs to be invariant under one translation per test. -/
theorem affine_cancel (f : Ω → {v // L v = b}) (w : Ω → ℝ)
    (z : V) (hz : L z = 0) (ht : t z ≠ 0)
    (inv : ∀ v, push f w (translateFiber L b z hz v) = push f w v) :
    ∑ a, w a * sign (t (f a).val) = 0 := by
  let := Fintype.ofFinite {v // L v = b}
  rw [← push_sum f w (fun v => sign (t v.val))]
  have he := Equiv.sum_comp (translateFiber L b z hz)
    (fun v => push f w v * sign (t v.val))
  have hs : sign (t z) = -1 := ite_eq_right ht
  have ha (v) : (translateFiber L b z hz v).val = v.val + z := rfl
  simp only [inv,ha,map_add,sign_add,hs,mul_one,mul_neg,sum_neg_distrib] at he
  linarith

theorem affine_cancel_iff (f : Ω → {v // L v = b}) (w : Ω → ℝ)
    (pos : 0 < ∑ a, w a) (c : ℝ) (flat : push f w = fun _ => c) :
    ∑ a, w a * sign (t (f a).val) = 0 ↔ t ∉ range L.dualMap := by
  constructor
  · intro h
    rintro ⟨l,rfl⟩
    have hc (a : Ω) : L.dualMap l (f a).val = l b := congrArg l (f a).property
    simp_rw [hc,← sum_mul] at h
    exact (mul_ne_zero pos.ne' (show sign (l b) ≠ 0 by unfold sign; split <;> norm_num)) h
  intro hn
  obtain ⟨z,hz,ht⟩ := (outside_iff L t).mp hn
  exact affine_cancel L b t f w z hz ht (fun _ => by rw [flat])

end Nilsson.Sampling.Binary
end
