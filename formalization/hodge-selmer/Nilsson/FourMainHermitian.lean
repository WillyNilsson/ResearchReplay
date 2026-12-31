module

public import Nilsson.FourMainGalois
public import Mathlib.Tactic.Ring

/-! # The trace-Hermitian form in Lemma det -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Module

variable {k F V : Type*} [Field k] [Field F] [Algebra k F]
    [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V]

/-- The rational alternating form and the conjugation adjoint
supplied by the auxiliary variety. -/
structure Polarized (k F V : Type*) [Field k] [Field F] [Algebra k F]
    [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V] where
  c : F ≃ₐ[k] F
  invol : ∀ a, c (c a) = a
  δ : F
  ne : δ ≠ 0
  imag : c δ = -δ
  ψ : V →ₗ[k] V →ₗ[k] k
  skew : ∀ x y, ψ x y = -ψ y x
  adj : ∀ a x y, ψ (a • x) y = ψ x (c a • y)
  nd : ∀ x, (∀ y, ψ x y = 0) → x = 0

namespace Polarized
variable (P : Polarized k F V)

def eval (x y : V) : F →ₗ[k] k where
  toFun a := P.ψ (a • x) y
  map_add' a b := by simp [add_smul]
  map_smul' t a := by
    rw [smul_assoc,map_smul,LinearMap.smul_apply]
    rfl

theorem trace_conj (a : F) : Algebra.trace k F a = Algebra.trace k F (P.c a) := by
  refine Algebra.trace_eq_of_equiv_equiv (RingEquiv.refl k) P.c.toRingEquiv ?_ a
  ext t
  exact (P.c.commutes t).symm

variable [FiniteDimensional k F] [Algebra.IsSeparable k F]

def herm (x y : V) : F :=
  P.δ⁻¹ * ((Algebra.traceForm k F).toDual (traceForm_nondegenerate k F)).symm (P.eval x y)

theorem trace (a : F) (x y : V) :
    Algebra.trace k F (a * P.δ * P.herm x y) = P.ψ (a • x) y := by
  let e := (Algebra.traceForm k F).toDual (traceForm_nondegenerate k F)
  have he : e (e.symm (P.eval x y)) a = P.eval x y a :=
    LinearMap.congr_fun (e.apply_symm_apply (P.eval x y)) a
  change Algebra.trace k F (e.symm (P.eval x y) * a) = _ at he
  rw [herm, mul_assoc a, mul_inv_cancel_left₀ P.ne,mul_comm]
  exact he

theorem ext {x y : F} (h : ∀ a, Algebra.trace k F (a * P.δ * x) =
    Algebra.trace k F (a * P.δ * y)) : x = y := by
  apply mul_left_cancel₀ P.ne
  apply ((Algebra.traceForm k F).toDual (traceForm_nondegenerate k F)).injective
  ext1 a
  change Algebra.trace k F (P.δ * x * a) = Algebra.trace k F (P.δ * y * a)
  rw [mul_comm _ a,mul_comm (P.δ*y) a,← mul_assoc,← mul_assoc]
  exact h a

theorem unique (f : V → V → F)
    (h : ∀ a x y, Algebra.trace k F (a * P.δ * f x y) = P.ψ (a • x) y) :
    f = P.herm := by
  funext x y
  apply P.ext
  intro a
  rw [P.trace,h]

theorem symmetry (x y : V) : P.herm y x = P.c (P.herm x y) := by
  apply P.ext
  intro a
  rw [P.trace,P.adj,P.skew,P.trace_conj (a * P.δ * P.c (P.herm x y)),
    map_mul P.c,map_mul P.c,P.invol,P.imag,mul_neg,neg_mul,map_neg,P.trace]

theorem add (x z y : V) : P.herm (x+z) y = P.herm x y + P.herm z y := by
  apply P.ext
  intro a
  rw [mul_add,map_add,P.trace,P.trace,P.trace,smul_add,map_add,LinearMap.add_apply]

theorem smul (b : F) (x y : V) : P.herm (b • x) y = b * P.herm x y := by
  apply P.ext
  intro a
  rw [show a * P.δ * (b * P.herm x y) = a * b * P.δ * P.herm x y by ring,
    P.trace,P.trace,mul_smul]

theorem add_right (x y z : V) : P.herm x (y+z) = P.herm x y + P.herm x z := by
  rw [P.symmetry (y+z),P.add,map_add,← P.symmetry,← P.symmetry]

theorem smul_right (b : F) (x y : V) : P.herm x (b • y) = P.c b * P.herm x y := by
  rw [P.symmetry (b • y),P.smul,map_mul,← P.symmetry]

theorem nondegenerate (x : V) (h : ∀ y, P.herm x y = 0) : x = 0 := by
  apply P.nd
  intro y
  simpa [h y] using (P.trace 1 x y).symm

/-- The diagonal copy is an isotropic subspace of exactly half
dimension in the opposite pair, equation pad. -/
theorem split [FiniteDimensional F V] :
    ∃ B : Submodule F (V × V), finrank F B = finrank F V ∧
      2 * finrank F B = finrank F (V × V) ∧
      ∀ x ∈ B, ∀ y ∈ B, P.herm x.1 y.1 - P.herm x.2 y.2 = 0 := by
  let e : V →ₗ[F] (V × V) := LinearMap.id.prod LinearMap.id
  have hi : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have he := LinearMap.finrank_range_of_inj hi
  refine ⟨LinearMap.range e,he,?_,?_⟩
  · rw [he,finrank_prod,two_mul]
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact sub_self _

end Polarized
end Nilsson.FourMain

#print axioms Nilsson.FourMain.Polarized.unique
#print axioms Nilsson.FourMain.Polarized.symmetry
#print axioms Nilsson.FourMain.Polarized.smul_right
#print axioms Nilsson.FourMain.Polarized.nondegenerate
#print axioms Nilsson.FourMain.Polarized.split
