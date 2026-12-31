module

public import Nilsson.CochainPrescription

/-!
A relative obstruction column. Adjoin a fixed integral coordinate
to subtract the residual at the origin. This removes the need to know
any relation between the two cochain targets in a selected column.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian.EntryData

open Obstruction Weighted Selmer Digits Module
open scoped Classical

attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a
  Rows.finite Source.uGroup Source.zGroup Source.uModule Source.zModule
  Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule
  EntryData.xGroup EntryData.yGroup

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def subtractBase (f : X →+ Y) (a : Y) : X × ℤ →+ Y where
  toFun z := f z.1 - z.2 • a
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]
    abel

def project (f : X →+ Y) : X × ℤ →+ Y := f.comp (AddMonoidHom.fst X ℤ)

theorem signed_subtract {B J : Type} [Fintype J] {op : Bits B → X →+ Y}
    {σ : J → Bits B →ₗ[F] F} {H : J → X →+ Y}
    (d : Signed op σ H) (a : Y) :
    Signed (fun s => subtractBase (op s) a) σ (fun j => project (H j)) := by
  intro s
  ext z
  change op s z.1 - z.2 • a = op 0 z.1 - z.2 • a + (2 : ℕ) • (∑ j, (σ j s).val • project (H j)) z
  rw [d s,AddMonoidHom.add_apply,nsmul_apply,apply_sum,apply_sum,add_sub_right_comm]
  rfl

variable {C W : Type} [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]
  {Q : Source C W} {T : Switch Q.frame} {n : ℕ} {B : Type} {x y : W} {m : Bits B → ℕ}
    (P : EntryData Q T n B y x m)

theorem residual_zero : P.modY (P.residual 0) = 0 := by
  have he := P.projection (P.modX (P.lift 0))
  rw [← P.reduce_op,← P.reduce_inv,P.eliminated,map_zero] at he
  exact he.symm.trans (map_zero T.D)

def relativeValue (m : Bits B → ℕ) (n : ℕ) (s : Bits B) :=
  m s + (2^(n+2) - 1) * m 0

theorem relative_output (s : Bits B) :
    (2 : R (n+3)) * ↑(relativeValue m n s) = P.τ (P.op s (P.lift s) - P.residual 0) := by
  have hz : (2 : R (n+3))^(n+3) = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(n+3))
  rw [map_sub,residual,← P.output,← P.output,relativeValue,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,mul_add,
    ← mul_assoc,mul_sub,mul_one,← pow_succ',hz]
  simp [sub_eq_add_neg]

def relative : EntryData Q T n B y x (relativeValue m n) where
  X := P.X × ℤ
  Y := P.Y
  modX := project P.modX
  modY := P.modY
  even := P.even
  cancel := P.cancel
  op s := subtractBase (P.op s) (P.residual 0)
  lift s := (P.lift s,1)
  τ := P.τ
  test := P.test
  kill := P.kill
  same := P.same
  reduce_op u := by
    change P.modY (P.op 0 u.1 - u.2 • P.residual 0) = T.D (P.modX u.1)
    rw [map_sub,map_zsmul,P.residual_zero,smul_zero,sub_zero,P.reduce_op]
  reduce_test := P.reduce_test
  output s := by
    change 2 * ↑(relativeValue m n s) = P.τ (P.op s (P.lift s) - (1:ℤ) • P.residual 0)
    rw [one_smul,P.relative_output]
  V := P.V.prod ⊥
  inv := P.inv.prod 0
  fixed s := ⟨P.fixed s,by simp⟩
  left u hu := by
    have hz : u.2 = 0 := hu.2
    change (P.inv (P.op 0 u.1 - u.2 • P.residual 0), (0:ℤ)) = u
    rw [hz,zero_smul,sub_zero,P.left _ hu.1]
    exact Prod.ext rfl hz.symm
  eliminated s := by
    change (P.inv (P.op s (P.lift s) - (1:ℤ) • P.residual 0), (0:ℤ)) = 0
    rw [one_smul,map_sub,residual,P.eliminated,P.eliminated,sub_zero]
    rfl
  split := P.split
  reduce_inv := P.reduce_inv
  projection := P.projection
  base := P.base
  σ := P.σ
  H j := project (P.H j)
  signed := signed_subtract P.signed _
  reduce_H j v := P.reduce_H j v.1

theorem relative_residual (s : Bits B) :
    P.relative.residual s = P.residual s - P.residual 0 := by
  change P.residual s - (1:ℤ) • P.residual 0 = _
  rw [one_smul]

theorem relative_lifts : P.relative.Lifts := by
  refine ⟨0,0,?_⟩
  rw [smul_zero,add_zero,smul_zero]
  change P.relative.residual 0 = 0
  rw [relative_residual,sub_self]
  rfl
end Nilsson.Hessian.EntryData
