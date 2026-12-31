module

public import Nilsson.FourMainLocal
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# An omitted orthogonal determinant costs a single reflection

The selected reflection is lifted only on its own Lie ideal.
Every form-preserving normalizer reduces to the special orthogonal
case after at most one such correction.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem isometry_det (q : LinearMap.BilinForm K V) (hn : q.Nondegenerate)
    (f : V ≃ₗ[K] V) (hf : ∀ x y, q (f x) (f y) = q x y) :
    LinearEquiv.det f = 1 ∨ LinearEquiv.det f = -1 := by
  let e := q.toDual hn
  have he : f.toLinearMap.dualMap =
      e.toLinearMap.comp (f.symm.toLinearMap.comp e.symm.toLinearMap) := by
    ext x y
    obtain ⟨v,rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    change q v (f y) = q (f.symm v) y
    simpa using hf (f.symm v) y
  have hdet := LinearMap.det_dualMap f.toLinearMap
  rw [he,LinearMap.det_conj,← LinearEquiv.coe_det,← LinearEquiv.coe_det] at hdet
  have hi : (LinearEquiv.det f)⁻¹ = LinearEquiv.det f := by
    rw [← map_inv]
    exact Units.ext hdet
  exact Units.eq_or_eq_neg_of_sq_eq_sq (LinearEquiv.det f) 1 (by rw [one_pow,pow_two]; exact (congrArg (· * LinearEquiv.det f) hi.symm).trans (inv_mul_cancel _))

universe u

variable {G I R : Type*} [Group G] {T : Column.{_,_,u} G K}
  {C : CM G K I} {N : Subgroup G} {A : R → Ideal T} {i : R}
  {X : Column.{_,_,u} G K}

/-- The reflection may be chosen arbitrarily among the available
orientation-reversing lifts. -/
theorem vector_omitted (e : (A i).Occurs X) (p : Column.Pair C X X)
    (hn : (show LinearMap.BilinForm K X.V from p.q).Nondegenerate)
    (reflection : ∃ h ∈ N, C.trivial h ∧ LinearEquiv.det (X.act h) = -1 ∧
      ∀ j, j ≠ i → (A j).adjoint h = 1)
    (so : ∀ a, (A i).Lie a → ∀ f, e.Twist a f → LinearEquiv.det f = 1 →
      (∀ x y, p.q (f x) (f y) = p.q x y) → a ∈ localAd C N A i) :
    Ideal.Diagram C (A i) (localAd C N A i) := by
  apply Ideal.Diagram.omitted e p
  intro a ha f hf hq
  rcases isometry_det _ hn f hq with h|h
  · exact so a ha f hf h hq
  obtain ⟨r,hr,ht,hd,hj⟩ := reflection
  have hlie : (A i).Lie ((A i).adjoint r * a) := by
    intro x y
    change (A i).adjoint r (a _) = _
    rw [ha,(A i).normal]
    rfl
  have htw : e.Twist ((A i).adjoint r * a) (X.act r * f) := by
    intro x v
    change X.act r (f _) = _
    rw [hf,e.intertwine]
    rfl
  have hdet : LinearEquiv.det (X.act r * f) = 1 := by rw [map_mul,h,hd,neg_mul_neg,one_mul]
  have hform (x y : X.V) : p.q ((X.act r * f) x) ((X.act r * f) y) = p.q x y :=
    (p.action ht (f x) (f y)).trans (hq x y)
  obtain ⟨g,hg,hc,he,hj'⟩ := so _ hlie _ htw hdet hform
  refine ⟨r⁻¹*g,N.mul_mem (N.inv_mem hr) hg,C.correct hc ht,?_,?_⟩
  · rw [map_mul,map_inv,he,inv_mul_cancel_left]
  intro j hjn
  rw [map_mul,map_inv,hj j hjn,hj' j hjn,inv_one,one_mul]

end Nilsson.FourMain

#print axioms Nilsson.FourMain.isometry_det
#print axioms Nilsson.FourMain.vector_omitted
