module

public import Nilsson.EliminatedEntry

/-!
Changing the affine origin of a signed family. Rebuilding the inverse
requires only exponent bounds on the source, not finite rank.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction Weighted

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

def series (A : X →+ X) : ℕ → X →+ X
  | 0 => 0
  | k+1 => AddMonoidHom.id X + A.comp (series A k)

theorem series_error (A : X →+ X) (h : ∀ x, ∃ y, A x = (2 : ℕ) • y) (k : ℕ) (x : X) :
    ∃ z, series A k (x - A x) = x - (2^k : ℕ) • z := by
  induction k with
  | zero => exact ⟨x, by simp [series]⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨y,hy⟩ := h z
    refine ⟨y,?_⟩
    rw [series, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
      hz, map_sub, map_nsmul, hy, smul_smul, pow_succ]
    abel

theorem series_inverse (A : X →+ X) (h : ∀ x, ∃ y, A x = (2 : ℕ) • y) (k : ℕ)
    (bound : ∀ x : X, (2^k : ℕ) • x = 0) (x : X) : series A k (x - A x) = x := by
  obtain ⟨z,hz⟩ := series_error A h k x
  rw [hz, bound, sub_zero]

def changeSign (a : F) (H : X →+ Y) : X →+ Y := if a = 0 then H else -H

theorem sign_add (a b : F) (H : X →+ Y) :
    (a+b).val • H = a.val • H + b.val • changeSign a H := by
  rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) a with rfl | rfl <;>
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) b with rfl | rfl <;>
    simp [changeSign, twice]

variable {B J : Type} [Fintype J]

theorem Signed.translate {op : Bits B → X →+ Y} {σ : J → Bits B →ₗ[F] F}
    {H : J → X →+ Y} (d : Signed op σ H) (c : Bits B) :
    Signed (fun s => op (c+s)) σ (fun j => changeSign (σ j c) (H j)) := by
  intro s
  dsimp only
  rw [add_zero, d (c+s), d c]
  simp only [map_add, sign_add, Finset.sum_add_distrib, smul_add, add_assoc]

namespace EntryData

attribute [local instance] Rows.finite Source.uGroup Source.zGroup Source.uModule Source.zModule
  Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule
  EntryData.xGroup EntryData.yGroup

variable {C W : Type} [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]
  {Q : Source C W} {T : Switch Q.frame} {n : ℕ} {x y : W} {m : Bits B → ℕ}
  (P : EntryData Q T n B y x m)

/-- The only extra requirement for translating the base, automatic for
modules over the ring of precision n+3. -/
def Bounded : Prop := ∀ u : P.X, (2^(n+3) : ℕ) • u = 0

def perturb (c : Bits B) := P.inv.comp (P.op 0 - P.op c)

theorem perturb_two (c : Bits B) (v : P.X) : ∃ w, P.perturb c v = (2 : ℕ) • w := by
  obtain ⟨z,hz⟩ := P.signed.two c v
  exact ⟨P.inv z, by rw [perturb, AddMonoidHom.comp_apply, hz, map_nsmul]⟩

def inverseAt (c : Bits B) := (series (P.perturb c) (n+3)).comp P.inv

theorem leftAt (h : P.Bounded) (c : Bits B) (v : P.X) (hv : v ∈ P.V) :
    P.inverseAt c (P.op c v) = v := by
  have he : P.inv (P.op c v) = v - P.perturb c v := by
    rw [perturb, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, map_sub,
      P.left v hv, sub_sub_cancel]
  rw [inverseAt, AddMonoidHom.comp_apply, he]
  exact series_inverse _ (P.perturb_two c) _ h v

theorem inverse_mod (c : Bits B) (v : P.Y) :
    P.modX (P.inverseAt c v) = P.split (P.modY v) := by
  rw [inverseAt, AddMonoidHom.comp_apply, series, AddMonoidHom.add_apply,
    AddMonoidHom.id_apply, AddMonoidHom.comp_apply]
  obtain ⟨z,hz⟩ := P.perturb_two c (series (P.perturb c) (n+2) (P.inv v))
  rw [hz, reduce_even, P.reduce_inv]

theorem op_mod (c : Bits B) (u : P.X) : P.modY (P.op c u) = T.D (P.modX u) := by
  rw [P.signed c, AddMonoidHom.add_apply, nsmul_apply, reduce_even, P.reduce_op]

/-- Supply the entire shifted entry model by a finite geometric sum. -/
def translate (h : P.Bounded) (c : Bits B) :
    EntryData Q T n B y x (fun s => m (c+s)) where
  X := P.X
  Y := P.Y
  modX := P.modX
  modY := P.modY
  even := P.even
  cancel := P.cancel
  op s := P.op (c+s)
  lift s := P.lift (c+s)
  τ := P.τ
  test := P.test
  kill := P.kill
  same := P.same
  reduce_op := P.op_mod _
  reduce_test := P.reduce_test
  output s := P.output (c+s)
  V := P.V
  inv := P.inverseAt c
  fixed s := by
    have hu := P.V.sub_mem (P.fixed (c+s)) (P.fixed (c+0))
    rwa [sub_sub_sub_cancel_right] at hu
  left := by rw [add_zero]; exact P.leftAt h c
  eliminated s := by
    rw [inverseAt, AddMonoidHom.comp_apply, P.eliminated, map_zero]
  split := P.split
  reduce_inv := P.inverse_mod c
  projection := P.projection
  base := by rw [P.same_input]; exact P.base
  σ := P.σ
  H j := changeSign (P.σ j c) (P.H j)
  signed := P.signed.translate c
  reduce_H := by
    intro j v
    unfold changeSign
    split
    · exact P.reduce_H j v
    · rw [AddMonoidHom.neg_apply, map_neg, P.reduce_H]
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]

/-- Cancel the common factor two and retain the next bit. -/
theorem cancel_bit {a b : ℕ} (u : R (n+3))
    (h : 2 * ↑a - 2 * ↑b = (2 : ℕ) • u) :
    (↑a : F) = ↑b + bit (low n u) := by
  have he : 2 * a ≡ 2 * (b + u.val) [MOD 2^(n+3)] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_ofNat,
      mul_add, add_comm (2 * (↑b : R (n+3))), ← sub_eq_iff_eq_add]
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h
  have e : bit (low n u) = (↑u.val : F) := by
    rw [← map_natCast bit, ← map_natCast (low n), ZMod.natCast_zmod_val]
  rw [e, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  have he' := he.of_dvd (show 4 ∣ 2^(n+3) from pow_dvd_pow 2 (show 2 ≤ n+3 by omega))
  unfold Nat.ModEq at *
  omega

/-- The first variation is the original pairing on the surviving vectors.
Here A can be arbitrary, including directions changing the first pairing. -/
theorem variation (s : Bits B) (A : C) (hs : ∀ j, P.σ j s = Q.rows.χ j A) :
    (↑(m s) : F) = ↑(m 0) + Q.test y (Q.rows.L A (Q.w x)) := by
  let v := P.step s (P.lift s)
  have e : P.modY v = Q.rows.L A (Q.w x) := by
    unfold v step
    simp only [hs]
    rw [reduce_sum _ _ _ _ P.reduce_H (fun j => Q.rows.χ j A), P.same_input]
    change Q.rows.L A (P.modX (P.lift 0)) = _
    rw [← sub_eq_zero, ← map_sub]
    exact T.L_zero A _ P.base
  have he : 2 * (↑(m s) : R (n+3)) - 2 * ↑(m 0) =
      (2 : ℕ) • P.τ (v - P.op 0 (P.inv v)) := by
    rw [P.output, P.output, ← map_sub, ← map_nsmul]
    exact congrArg P.τ (P.residual_shift s)
  have hk : P.test (P.modY (P.op 0 (P.inv v))) = 0 := by
    rw [P.reduce_op]
    exact P.kill _
  have hu : P.test (Q.rows.L A (Q.w x)) = Q.test y (Q.rows.L A (Q.w x)) :=
    P.same _ (T.L_rows A (Q.w x))
  rw [cancel_bit _ he, P.reduce_test, map_sub, map_sub, hk, sub_zero, e, hu]

end EntryData
end Nilsson.Hessian
