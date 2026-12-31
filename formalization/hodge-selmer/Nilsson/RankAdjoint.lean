module

public import Nilsson.TracePowers
public import Nilsson.ProjectorLift
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-! Adjoint operations for symmetric and alternating perfect forms. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

structure Pairing (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  B : V ≃ₗ[k] Dual k V
  σ : k
  flip : ∀ x y, B x y = σ * B y x

namespace Pairing
variable (P : Pairing k V)

def adj : End k V →ₗ[k] End k V :=
  P.B.symm.conj.toLinearMap.comp (Dual.transpose (R := k))

theorem adj_apply (a : End k V) (x y : V) :
    P.B (P.adj a x) y = P.B x (a y) := by
  change P.B (P.B.symm ((Dual.transpose (R := k) a) (P.B x))) y = _
  rw [P.B.apply_symm_apply]
  rfl

theorem ext_end {a b : End k V} (h : ∀ x y, P.B (a x) y = P.B (b x) y) : a = b :=
  LinearMap.ext (fun x => P.B.injective (LinearMap.ext (h x)))

theorem adj_adj (a : End k V) : P.adj (P.adj a) = a := by
  apply P.ext_end
  intro x y
  rw [adj_apply,P.flip x,adj_apply,← P.flip]

theorem adj_one : P.adj 1 = 1 := by
  apply P.ext_end
  intro x y
  rw [adj_apply]
  rfl

theorem adj_mul (a b : End k V) : P.adj (a*b) = P.adj b * P.adj a := by
  apply P.ext_end
  intro x y
  rw [mul_apply_eq_comp,adj_apply,mul_apply_eq_comp,adj_apply,adj_apply]

theorem trace_adj [FiniteDimensional k V] (a : End k V) :
    trace k V (P.adj a) = trace k V a := by
  change trace k V (P.B.symm.conj (Dual.transpose a)) = _
  rw [trace_conj',trace_transpose']

theorem adj_correct (a : End k V) (ha : P.adj a = a) (n : ℕ) :
    P.adj (Projector.correct a n) = Projector.correct a n := by
  refine Projector.preserve (fun x => P.adj x = x) ?_ a ha n
  intro x hx
  have t2 : P.adj 2 = 2 := by
    rw [show (2 : End k V) = 1+1 from one_add_one_eq_two.symm,map_add,adj_one]
  have t3 : P.adj 3 = 3 := by
    rw [show (3 : End k V) = 2+1 by norm_num,map_add,adj_one,t2]
  rw [Projector.step,adj_mul,adj_mul,map_sub,adj_mul,t2,t3,hx]
  noncomm_ring

/-- On the surviving summand the restricted form is still nonsingular. -/
theorem separates {p : End k V} (h : P.adj p = p) (e : IsIdempotentElem p)
    (x : V) (hx : x ∈ range p) (ht : ∀ y ∈ range p, P.B x y = 0) : x = 0 := by
  have he : p x = x := by
    obtain ⟨y,rfl⟩ := hx
    exact DFunLike.congr_fun e.eq y
  apply P.B.injective
  apply LinearMap.ext
  intro y
  rw [map_zero,LinearMap.zero_apply]
  have hy := P.adj_apply p x y
  rw [h,he] at hy
  exact hy.trans (ht _ ⟨y,rfl⟩)

end Pairing
end Nilsson.CycleRank
