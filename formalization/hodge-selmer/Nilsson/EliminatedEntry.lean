module

public import Nilsson.SignHessian

/-!
Variation at every level of a tested obstruction entry. Fixed kernel
coordinates force the residual to be constant modulo four in every
allowed direction, including for columns outside the starting radical.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction Weighted

attribute [local instance] Rows.finite Source.uGroup Source.zGroup Source.uModule Source.zModule
  Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule Switch.jGroup Switch.jModule

variable {C W : Type*} [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]

/-- Passing a single inhomogeneous equation through the simultaneous
switch. This step uses no output row. -/
theorem Switch.solvable {P : Frame C W} (T : Switch P) (A : C) (x : W)
    (hx : ∀ y, P.test y (P.L A (P.w x)) = 0) :
    P.L A (P.w x) ∈ LinearMap.range T.D := by
  obtain ⟨u,hu⟩ := P.liftable A x hx
  obtain ⟨w,hw⟩ := T.onto (T.loc u)
  have e : P.D (u - P.w w) = P.L A (P.w x) := by
    rw [map_sub, P.kernel, sub_zero, hu]
  obtain ⟨z,_,hz⟩ := T.toNew (u - P.w w) (by rw [e]; exact T.L_rows _ _)
    (by rw [map_sub, hw, sub_self])
  exact ⟨_,hz.trans e⟩

/-- Elimination data for one tested entry, with input x and output y.
The coefficient operators of the varying signs are given before
elimination. The fixed inverse is reduced to an inverse on the image
of the mod-two operator. No residual divisibility is assumed. -/
structure EntryData (Q : Source C W) (T : Switch Q.frame) (n : ℕ) (B : Type)
    (y x : W) (m : Bits B → ℕ) where
  X : Type
  Y : Type
  [xGroup : AddCommGroup X]
  [yGroup : AddCommGroup Y]
  modX : X →+ Q.U
  modY : Y →+ Q.Z
  even : ∀ v, modY v = 0 → ∃ w, v = (2 : ℕ) • w
  cancel : ∀ u v, (4 : ℕ) • u = (4 : ℕ) • v → modY u = modY v
  op : Bits B → X →+ Y
  lift : Bits B → X
  τ : Y →+ R (n+3)
  test : Q.Z →ₗ[F] F
  kill : ∀ u, test (T.D u) = 0
  same : ∀ z ∈ T.unchanged, test z = Q.test y z
  reduce_op : ∀ u, modY (op 0 u) = T.D (modX u)
  reduce_test : ∀ v, bit (low n (τ v)) = test (modY v)
  output : ∀ s, (2 : R (n+3)) * ↑(m s) = τ (op s (lift s))
  V : AddSubgroup X
  inv : Y →+ X
  fixed : ∀ s, lift s - lift 0 ∈ V
  left : ∀ v ∈ V, inv (op 0 v) = v
  eliminated : ∀ s, inv (op s (lift s)) = 0
  split : Q.Z →ₗ[F] Q.U
  reduce_inv : ∀ v, modX (inv v) = split (modY v)
  projection : ∀ u, T.D (split (T.D u)) = T.D u
  base : modX (lift 0) - Q.w x ∈ T.aux
  σ : Q.rows.J → Bits B →ₗ[F] F
  H : Q.rows.J → X →+ Y
  signed : Signed op σ H
  reduce_H : ∀ j v, modY (H j v) = Q.rows.H j (modX v)

attribute [local instance] EntryData.xGroup EntryData.yGroup

namespace EntryData

variable {Q : Source C W} {T : Switch Q.frame} {n : ℕ} {B : Type} {x y : W} {m : Bits B → ℕ}
    (P : EntryData Q T n B y x m)

def step (s : Bits B) := ∑ j, (P.σ j s).val • P.H j

def residual (s : Bits B) := P.op s (P.lift s)

theorem shift (s : Bits B) :
    P.lift s - P.lift 0 = -((2 : ℕ) • P.inv (P.step s (P.lift s))) := by
  have he := P.left _ (P.fixed s)
  rw [map_sub, map_sub, P.eliminated, sub_zero] at he
  rw [← he]
  apply eq_neg_of_add_eq_zero_left
  have hs := P.eliminated s
  rw [P.signed s, AddMonoidHom.add_apply, nsmul_apply, map_add, map_nsmul] at hs
  exact hs

theorem same_input (s : Bits B) : P.modX (P.lift s) = P.modX (P.lift 0) := by
  rw [← sub_eq_zero, ← map_sub, P.shift, map_neg, map_nsmul, two_nsmul,
    ← two_smul F, show (2 : F) = 0 by decide, zero_smul, neg_zero]

theorem residual_shift (s : Bits B) :
    let v := P.step s (P.lift s)
    P.residual s - P.residual 0 = (2 : ℕ) • (v - P.op 0 (P.inv v)) := by
  dsimp only [residual]
  rw [P.signed s, AddMonoidHom.add_apply, nsmul_apply, add_sub_right_comm, ← map_sub,
    P.shift, map_neg, map_nsmul]
  unfold step
  abel

theorem image_even (v : P.Y) (h : P.modY v ∈ LinearMap.range T.D) :
    ∃ z, v - P.op 0 (P.inv v) = (2 : ℕ) • z := by
  obtain ⟨u,hu⟩ := h
  apply P.even
  rw [map_sub, P.reduce_op, P.reduce_inv, ← hu, P.projection]
  exact sub_self _

theorem unchanged (s : Bits B) (A : C)
    (hs : ∀ j, P.σ j s = Q.rows.χ j A)
    (hx : ∀ w, Q.test w (Q.rows.L A (Q.w x)) = 0) :
    ∃ z, P.residual s - P.residual 0 = (4 : ℕ) • z := by
  have he : P.modY (P.step s (P.lift s)) = Q.rows.L A (Q.w x) := by
    unfold step
    simp only [hs]
    rw [reduce_sum _ _ _ _ P.reduce_H (fun j => Q.rows.χ j A), P.same_input]
    change Q.rows.L A (P.modX (P.lift 0)) = _
    rw [← sub_eq_zero, ← map_sub]
    exact T.L_zero A _ P.base
  obtain ⟨z,hz⟩ := P.image_even (P.step s (P.lift s)) (he ▸ T.solvable A x hx)
  refine ⟨z, ?_⟩
  rw [P.residual_shift, hz, smul_smul]
  rfl

/-- In radical columns, it suffices to have *some* lift at four at
the single starting parameter. -/
def Lifts : Prop := ∃ a r, P.op 0 (P.lift 0 + (2 : ℕ) • a) = (4 : ℕ) • r

theorem initial_four (h : P.Lifts) : ∃ z, P.residual 0 = (4 : ℕ) • z := by
  obtain ⟨a,r,he⟩ := h
  rw [map_add, map_nsmul] at he
  have hv := congrArg P.inv he
  rw [map_add, map_nsmul, P.eliminated, zero_add, map_nsmul] at hv
  obtain ⟨v,hv'⟩ := P.image_even (P.op 0 a)
    (by rw [P.reduce_op]; exact ⟨P.modX a, rfl⟩)
  have eu : (2 : ℕ) • (P.op 0 (P.inv (P.op 0 a))) = (4 : ℕ) • (P.op 0 (P.inv r)) := by
    rw [← map_nsmul, hv, map_nsmul]
  have ea := congrArg (fun z : P.Y => (2 : ℕ) • z) hv'
  simp only [smul_sub, eu, smul_smul] at ea
  refine ⟨r - v - P.op 0 (P.inv r), ?_⟩
  unfold residual
  rw [eq_sub_of_add_eq he, eq_add_of_sub_eq ea]
  abel

/-- First-pairing entries do not change under directions killing the input. -/
theorem first (s : Bits B) (hs : ∃ z, P.residual s - P.residual 0 = (4 : ℕ) • z) :
    m s ≡ m 0 [MOD 2] := by
  obtain ⟨z,hz⟩ := hs
  have he := congrArg P.τ hz
  unfold residual at he
  rw [map_sub, ← P.output, ← P.output, map_nsmul] at he
  let π : R (n+3) →+* ZMod 4 := ZMod.castHom
    (pow_dvd_pow 2 (show 2 ≤ n+3 by omega)) _
  have hv := congrArg π he
  simp only [map_sub, map_mul, map_ofNat, map_natCast, nsmul_eq_mul, Nat.cast_ofNat,
    show (4 : ZMod 4) = 0 by decide, zero_mul, sub_eq_zero] at hv
  have e : 2 * m s ≡ 2 * m 0 [MOD 4] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hv
  unfold Nat.ModEq at *
  omega

/-- A lifting column at all parameters, constructed from a lift at
one starting parameter and the allowed sign variations. -/
def column (h : P.Lifts)
    (hu : ∀ s, ∃ z, P.residual s - P.residual 0 = (4 : ℕ) • z) :
    Column n (Bits B) Q.U Q.Z T.D P.test m where
  X := P.X
  Y := P.Y
  modX := P.modX
  modY := P.modY
  cancel := P.cancel
  op := P.op
  lift := P.lift
  res s := (hu s).choose + (P.initial_four h).choose
  τ := P.τ
  reduce_op := P.reduce_op
  reduce_test := P.reduce_test
  vanish s := by
    rw [smul_add, ← (hu s).choose_spec, ← (P.initial_four h).choose_spec, sub_add_cancel]
    rfl
  output := P.output

def elimination (h : P.Lifts)
    (hu : ∀ s, ∃ z, P.residual s - P.residual 0 = (4 : ℕ) • z) :
    (P.column h hu).Elimination where
  V := P.V
  R := P.inv
  fixed := P.fixed
  left := P.left
  eliminated := P.eliminated

/-- All three conclusions needed in a selected column, including the
rows outside the radical of the starting pairing. -/
theorem selected [Fintype B] [DecidableEq B] (h : P.Lifts)
    (hu : ∀ s, ∃ z, P.residual s - P.residual 0 = (4 : ℕ) • z) :
    Good (fun s => (↑(2 * m s) : R (n+3))) ∧ (∀ s, 2 ∣ m s) ∧
    ∀ (g k : Bits B) (A B' : C), (∀ j, P.σ j g = Q.rows.χ j A) →
      (∀ j, P.σ j k = Q.rows.χ j B') →
      (∀ w, Q.test y (Q.rows.L A (Q.w w)) = 0) →
      (∀ w, Q.test y (Q.rows.L B' (Q.w w)) = 0) →
      (∀ w, Q.test w (Q.rows.L A (Q.w x)) = 0) →
      (∀ w, Q.test w (Q.rows.L B' (Q.w x)) = 0) →
      (↑(m (g+k) / 2) : F) - ↑(m g / 2) - (↑(m k / 2) - ↑(m 0 / 2)) =
        Q.frame.b A B' y x := by
  let col := P.column h hu
  let V := P.elimination h hu
  refine ⟨col.good P.signed V, fun s => (col.evaluate s).1, ?_⟩
  intro g k A B' hg hk hAy hBy hAx hBx
  have hf := col.sign_face Q.rows P.σ P.H P.signed P.reduce_H g k A B' hg hk
  exact T.hessian A B' y x hAy hBy hAx hBx P.test P.kill P.same col P.base g k
    (col.lift_square V g k _ _ _ hf)

end EntryData
end Nilsson.Hessian
