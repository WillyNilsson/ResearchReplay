module

public import Nilsson.FourSharpNormal

/-! # The induced monomial action attached to a stabilizer character -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice

open Module
open scoped Classical

variable {G K W D : Type*} [Group G] [Field K] [AddCommGroup W] [Module K W]

/-- We use the character only on the stabilizer of o. Its extension
as a function outside that stabilizer is arbitrary. -/
structure Inducing (G K D : Type*) [Group G] [Field K] where
  π : G →* Equiv.Perm D
  o : D
  r : D → G
  rep : ∀ i, π (r i) o = i
  χ : G → Kˣ
  one : χ 1 = 1
  mul : ∀ g h, π g o = o → π h o = o → χ (g*h) = χ g * χ h

namespace Inducing

variable (A : Inducing G K D) (u : Basis D K W)

def arrow (g : G) (i : D) : G := (A.r (A.π g i))⁻¹ * (g * A.r i)

theorem fixes (g : G) (i : D) : A.π (A.arrow g i) A.o = A.o := by
  simp [arrow,A.rep]
  exact (A.π _).symm_apply_eq.mpr (A.rep _).symm

theorem cocycle (g h : G) (i : D) :
    A.χ (A.arrow (g*h) i) = A.χ (A.arrow g (A.π h i)) * A.χ (A.arrow h i) := by
  rw [← A.mul _ _ (A.fixes _ _) (A.fixes _ _)]
  simp [arrow,mul_assoc]

def act (g : G) : W →ₗ[K] W :=
  u.constr K (fun i => (A.χ (A.arrow g i) : K) • u (A.π g i))

theorem act_basis (g : G) (i : D) :
    A.act u g (u i) = (A.χ (A.arrow g i) : K) • u (A.π g i) :=
  u.constr_basis _ _ _

theorem act_one : A.act u 1 = LinearMap.id := by
  apply u.ext
  intro i
  simp [act_basis,arrow,A.one]

theorem act_mul (g h : G) : A.act u (g*h) = (A.act u g).comp (A.act u h) := by
  apply u.ext
  intro i
  rw [LinearMap.comp_apply,act_basis,act_basis,map_smul,act_basis,A.cocycle,Units.val_mul,
    smul_smul,mul_comm,map_mul]
  rfl

def equiv (g : G) : W ≃ₗ[K] W where
  toLinearMap := A.act u g
  invFun := A.act u g⁻¹
  left_inv x := by
    change (A.act u g⁻¹).comp (A.act u g) x = x
    rw [← A.act_mul,inv_mul_cancel,A.act_one,LinearMap.id_apply]
  right_inv x := by
    change (A.act u g).comp (A.act u g⁻¹) x = x
    rw [← A.act_mul,mul_inv_cancel,A.act_one,LinearMap.id_apply]

def representation : G →* (W ≃ₗ[K] W) where
  toFun := A.equiv u
  map_one' := LinearEquiv.toLinearMap_injective (A.act_one u)
  map_mul' g h := LinearEquiv.toLinearMap_injective (A.act_mul u g h)

theorem action (g : G) (i : D) :
    A.representation u g (u i) = (A.χ (A.arrow g i) : K) • u (A.π g i) :=
  A.act_basis u g i

theorem stabilizer {g : G} (h : A.π g = 1) (i : D) :
    A.representation u g (u i) = (A.χ ((A.r i)⁻¹*(g*A.r i)) : K) • u i := by
  simp [action,arrow,h]

theorem transitive (i j : D) :
    ∃ (g : G) (a : K), a ≠ 0 ∧ A.representation u g (u i) = a • u j := by
  let g := A.r j * (A.r i)⁻¹
  have he : A.π g i = j := by
    have hh : (A.π (A.r i)).symm i = A.o :=
      (A.π (A.r i)).symm_apply_eq.mpr (A.rep i).symm
    simp [g,hh,A.rep]
  refine ⟨g,_,Units.ne_zero (A.χ (A.arrow g i)),?_⟩
  rw [A.action,he]

end Inducing
end Nilsson.FourSharp.Lattice

#print axioms Nilsson.FourSharp.Lattice.Inducing.cocycle
#print axioms Nilsson.FourSharp.Lattice.Inducing.representation
#print axioms Nilsson.FourSharp.Lattice.Inducing.transitive
