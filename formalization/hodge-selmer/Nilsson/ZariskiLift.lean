module

public import Nilsson.ZariskiEven

/-! Closure transfer for a relation with central signs. Image density
replaces an assumption that all points of the image have lifts. -/
@[expose] public section
noncomputable section
namespace Nilsson.MatrixClosure
open Module LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable (R : GL K V → GL K W → Prop)
variable (hneg : ∀ u v, R u v → R (LinearEquiv.neg K * u) v)
    (pairs : ∀ f ∈ entries K V, ∀ h ∈ entries K V, f * h ∈ factors R)

variable (H : Subgroup (GL K V)) (hn : LinearEquiv.neg K ∈ H)

include hneg pairs hn in
theorem transfer {p : GL K V → K} (hp : p ∈ poly K V) (hz : ∀ v ∈ H, p v = 0)
    {u : GL K V} {v : GL K W} (r : R u v)
    (hv : Locus {g | ∃ a ∈ H, R a g} v) :
    p u + p (LinearEquiv.neg K * u) = 0 := by
  obtain ⟨q,hq,e⟩ := polynomial R hneg pairs hp
  have he : q v = 0 := by
    apply hv q hq
    rintro g ⟨a,ha,hr⟩
    rw [← e a g hr,symmPart,hz a ha,hz _ (H.mul_mem hn ha),add_zero]
  exact (e u v r).trans he

include hneg pairs hn in
theorem lift_closed [CharZero K] (hH : Closed (H : Set (GL K V)))
    {u : GL K V} {v : GL K W} (r : R u v)
    (hv : Locus {g | ∃ a ∈ H, R a g} v) : u ∈ H := by
  apply hH
  intro p hp hz
  have h := transfer R hneg pairs H hn hp hz r hv
  have hs : ∀ a ∈ H, (p * p) a = 0 := by
    intro a ha
    rw [Pi.mul_apply,hz _ ha,mul_zero]
  have e := transfer R hneg pairs H hn (mul_mem hp hp) hs r hv
  rw [Pi.mul_apply,Pi.mul_apply,← neg_eq_iff_add_eq_zero.mpr h,neg_mul_neg,← two_mul] at e
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_left two_ne_zero)

end Nilsson.MatrixClosure
