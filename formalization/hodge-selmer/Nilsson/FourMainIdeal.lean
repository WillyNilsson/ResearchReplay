module

public import Nilsson.FourMainColumn

/-!
# Detecting each Lie ideal from a length-four projector

A projection onto the ideal is fixed as an endomorphism of the
endomorphism space. The resulting conjugation representation and
its restrictions to single columns are constructed here.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

variable {G K : Type*} [Group G] [Field K]

structure Ideal (T : Column G K) where
  J : Type*
  [add : AddCommGroup J]
  [mod : Module K J]
  bracket : J → J → J
  inc : J →ₗ[K] Module.End K T.V
  lie : ∀ a b, inc (bracket a b) = (inc a).comp (inc b) - (inc b).comp (inc a)
  p : Module.End K T.V →ₗ[K] J
  retract : ∀ a, p (inc a) = a
  fixed : ∀ g D, inc (p ((T.act g).conj D)) = (T.act g).conj (inc (p D))

attribute [instance] Ideal.add Ideal.mod

namespace Ideal
variable {T : Column G K} (A : Ideal T)

theorem injective : Function.Injective A.inc :=
  Function.LeftInverse.injective (f := A.inc) (g := A.p) A.retract

def rotate (g : G) : Module.End K A.J :=
  A.p.comp ((T.act g).conj.toLinearMap.comp A.inc)

theorem conjugate (g : G) (a : A.J) :
    A.inc (A.rotate g a) = (T.act g).conj (A.inc a) := by
  change A.inc (A.p ((T.act g).conj (A.inc a))) = _
  rw [A.fixed,A.retract]

theorem rotate_one (a : A.J) : A.rotate 1 a = a := by
  apply A.injective
  rw [A.conjugate,map_one]
  rfl

theorem rotate_mul (g h : G) (a : A.J) : A.rotate (g*h) a = A.rotate g (A.rotate h a) := by
  apply A.injective
  rw [A.conjugate,A.conjugate,A.conjugate,map_mul]
  rfl

def adjoint : G →* A.J ≃ₗ[K] A.J where
  toFun g := {
    A.rotate g with
    invFun := A.rotate g⁻¹
    left_inv := fun a => by change A.rotate g⁻¹ (A.rotate g a) = a; rw [← A.rotate_mul,inv_mul_cancel,A.rotate_one]
    right_inv := fun a => by change A.rotate g (A.rotate g⁻¹ a) = a; rw [← A.rotate_mul,mul_inv_cancel,A.rotate_one] }
  map_one' := LinearEquiv.ext A.rotate_one
  map_mul' g h := LinearEquiv.ext (A.rotate_mul g h)

theorem adjoint_inc (g : G) (a : A.J) :
    A.inc (A.adjoint g a) = (T.act g).conj (A.inc a) := A.conjugate g a

theorem normal (g : G) (a b : A.J) :
    A.adjoint g (A.bracket a b) = A.bracket (A.adjoint g a) (A.adjoint g b) := by
  apply A.injective
  rw [A.adjoint_inc,A.lie,A.lie,A.adjoint_inc,A.adjoint_inc,map_sub,
    LinearEquiv.conj_comp,LinearEquiv.conj_comp]

/-- The selected single-factor representation occurs as a column of T.
Stability under G is supplied by the two-slot Hodge projector. -/
structure Occurs (A : Ideal T) (X : Column G K) where
  ρ : A.J → Module.End K X.V
  simple : X.Simple ρ
  e : X.V →ₗ[K] T.V
  inj : Function.Injective e
  act : ∀ g v, e (X.act g v) = T.act g (e v)
  rep : ∀ a v, e (ρ a v) = A.inc a (e v)

variable {A} {X : Column G K}

theorem Occurs.intertwine (e : A.Occurs X) (g : G) (a : A.J) (v : X.V) :
    X.act g (e.ρ a v) = e.ρ (A.adjoint g a) (X.act g v) := by
  apply e.inj
  rw [e.act,e.rep,e.rep,e.act,A.adjoint_inc,LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]

theorem Occurs.scalar [IsAlgClosed K] (e : A.Occurs X) {g : G} (h : A.adjoint g = 1) :
    ∃ z, X.Scalar g z := by
  apply e.simple.schur
  intro a v
  rw [e.intertwine,h]
  rfl

end Ideal
end Nilsson.FourMain

#print axioms Nilsson.FourMain.Ideal.normal
#print axioms Nilsson.FourMain.Ideal.Occurs.intertwine
#print axioms Nilsson.FourMain.Ideal.Occurs.scalar
