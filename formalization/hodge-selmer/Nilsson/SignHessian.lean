module

public import Nilsson.CochainWeights
public import Nilsson.SwitchHessian

/-!
Grouping the cochain rows by their varying sign. Each row contributes
its character to the first operator and its tensor square to the mixed
operator. This supplies both identities needed by the Hessian argument.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction Weighted

variable {C W U Z : Type*} [AddCommGroup C] [Module F C] [AddCommGroup W]
  [Module F W] [AddCommGroup U] [AddCommGroup Z] [Module F U] [Module F Z]

/-- Joint linear sign characters and the corresponding operator blocks
modulo two. There are finitely many distinct characters when C is finite. -/
structure Rows (C U Z : Type*) [AddCommGroup C] [Module F C]
    [AddCommGroup U] [AddCommGroup Z] [Module F U] [Module F Z] where
  J : Type
  [finite : Fintype J]
  χ : J → C →ₗ[F] F
  H : J → U →ₗ[F] Z

attribute [local instance] Rows.finite

namespace Rows

variable (R : Rows C U Z)

def L : C →ₗ[F] U →ₗ[F] Z where
  toFun A := ∑ j, R.χ j A • R.H j
  map_add' := by intros; simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp only [map_smul, smul_assoc, Finset.smul_sum, RingHom.id_apply]

def N : C →ₗ[F] C →ₗ[F] U →ₗ[F] Z :=
  LinearMap.mk₂ F (fun A B => ∑ j, (R.χ j A * R.χ j B) • R.H j)
    (by intros; simp only [map_add, add_mul, add_smul, Finset.sum_add_distrib])
    (by intros; simp only [map_smul, smul_mul_assoc, smul_assoc, Finset.smul_sum])
    (by intros; simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib])
    (by intros; simp only [map_smul, mul_smul_comm, smul_assoc, Finset.smul_sum])

theorem symm (A B : C) : R.N A B = R.N B A := by
  change (∑ j, (R.χ j A * R.χ j B) • R.H j) = ∑ j, (R.χ j B * R.χ j A) • R.H j
  simp only [mul_comm]

theorem diag (A : C) : R.N A A = R.L A := by
  change (∑ j, (R.χ j A * R.χ j A) • R.H j) = ∑ j, R.χ j A • R.H j
  simp only [show ∀ x : F, x*x = x by decide]

end Rows

/-- Pre-switch model. The first-pairing test and four-lifting property
are the arithmetic input to the mod-two cochain calculation. -/
structure Source (C W : Type*) [AddCommGroup C] [Module F C]
    [AddCommGroup W] [Module F W] where
  U : Type
  Z : Type
  [uGroup : AddCommGroup U]
  [zGroup : AddCommGroup Z]
  [uModule : Module F U]
  [zModule : Module F Z]
  rows : Rows C U Z
  D : U →ₗ[F] Z
  w : W →ₗ[F] U
  test : W →ₗ[F] Z →ₗ[F] F
  kernel : ∀ x, D (w x) = 0
  exact : ∀ u, D u = 0 → ∃ x, w x = u
  liftable : ∀ A x, (∀ y, test y (rows.L A (w x)) = 0) →
    rows.L A (w x) ∈ LinearMap.range D

attribute [local instance] Source.uGroup Source.zGroup Source.uModule Source.zModule

def Source.frame (S : Source C W) : Frame C W where
  U := S.U
  Z := S.Z
  D := S.D
  w := S.w
  test := S.test
  L := S.rows.L
  N := S.rows.N
  symm := S.rows.symm
  diag := S.rows.diag
  kernel := S.kernel
  exact := S.exact
  liftable := S.liftable

variable {J X Y : Type*} [Fintype J] [AddCommGroup X] [AddCommGroup Y]

/-- Carry when two sign bits are added. This is the operator-level
counterpart of the entrywise carry in `eq:hessian`. -/
theorem signed_sum (a b : J → F) (H : J → X →+ Y) :
    (2 : ℕ) • (∑ j, (a j + b j).val • H j) =
      (2 : ℕ) • (∑ j, (a j).val • H j) + (2 : ℕ) • (∑ j, (b j).val • H j)
        + (4 : ℕ) • (-(∑ j, (a j * b j).val • H j)) := by
  have he : (∑ j, (a j + b j).val • H j) + (2 : ℕ) • (∑ j, (a j * b j).val • H j) =
      (∑ j, (a j).val • H j) + (∑ j, (b j).val • H j) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← add_smul, ← add_smul,
      show ∀ u v : F, (u+v).val + 2 * (u*v).val = u.val + v.val by decide]
  rw [eq_sub_iff_add_eq.mpr he]
  abel

theorem reduce_sum (π : Y →+ Z) (ρ : X →+ U) (H : J → X →+ Y) (M : J → U →ₗ[F] Z)
    (h : ∀ j x, π (H j x) = M j (ρ x)) (a : J → F) (x : X) :
    π ((∑ j, (a j).val • H j) x) = (∑ j, a j • M j) (ρ x) := by
  rw [apply_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_apply, map_nsmul, h, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul F,
    ZMod.natCast_zmod_val]

namespace Column
attribute [local instance] Column.xGroup Column.yGroup

variable {B : Type*} {n : ℕ} {D : U →ₗ[F] Z} {test : Z →ₗ[F] F} {m : Bits B → ℕ}
  (P : Column n (Bits B) U Z D test m)

/-- The same integral coefficients work for any two directions,
including coincident ones. The fixed starting sign is arbitrary. -/
theorem sign_face (R : Rows C U Z)
    (σ : R.J → Bits B →ₗ[F] F) (H : R.J → P.X →+ P.Y) (d : Signed P.op σ H)
    (red : ∀ j x, P.modY (H j x) = R.H j (P.modX x))
    (g h : Bits B) (A B' : C)
    (hg : ∀ j, σ j g = R.χ j A) (hh : ∀ j, σ j h = R.χ j B') :
    P.OpFace g h (R.L A) (R.L B') (R.N A B') := by
  let a := fun j => R.χ j A
  let b := fun j => R.χ j B'
  refine ⟨∑ j, (a j).val • H j, ∑ j, (b j).val • H j,
    -(∑ j, (a j*b j).val • H j), reduce_sum _ _ _ _ red a, reduce_sum _ _ _ _ red b,
    ?_, ?_, ?_, ?_⟩
  · intro x
    rw [AddMonoidHom.neg_apply, map_neg, reduce_sum _ _ _ _ red (fun j => a j*b j)]
    apply neg_eq_iff_add_eq_zero.mpr
    change (R.N A B') (P.modX x) + (R.N A B') (P.modX x) = 0
    rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]
  · simpa only [hg, a] using d g
  · simpa only [hh, b] using d h
  · rw [d (g+h)]
    simp only [map_add, hg, hh, a, b]
    rw [signed_sum (fun j => R.χ j A) (fun j => R.χ j B') H]
    abel

end Column
end Nilsson.Hessian
