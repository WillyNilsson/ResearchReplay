module

public import Nilsson.Obstruction
public import Nilsson.Weighted
import Mathlib.Tactic.Abel

/-!
Mixed coefficient at level eight in §7.1, equation `eq:obshess`.
The argument uses additive groups so it also applies to the infinite
cochain modules before passage to a matrix of finite size.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction Weighted

abbrev Eight := ZMod 8

def bit : Eight →+* F := ZMod.castHom (by decide : 2 ∣ 8) F

def low (k : ℕ) : R (k+3) →+* Eight :=
  ZMod.castHom (pow_dvd_pow 2 (show 3 ≤ k+3 by omega)) Eight

/-- Recover the lowest two bits of the entry from its tested obstruction.
The tested quantity is twice the entry. -/
theorem recover (m : ℕ) (u : Eight) (e : (2 : Eight) * ↑m = (4 : ℕ) • u) :
    2 ∣ m ∧ (↑(m / 2) : F) = bit u := by
  have he : (2 * m : ℕ) ≡ 4 * u.val [MOD 8] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 8).mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
      nsmul_eq_mul] using e
  have h : bit u = (↑u.val : F) := by
    rw [← map_natCast bit, ZMod.natCast_zmod_val]
  rw [h, ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq at *
  omega

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

theorem nsmul_apply (n : ℕ) (g : X →+ Y) (x : X) : (n • g) x = n • g x := rfl

variable [Module F Z]

theorem reduce_even (π : Y →+ Z) (v w : Y) :
    π (v + (2 : ℕ) • w) = π v := by
  rw [map_add, map_nsmul, two_nsmul, ← two_smul F, show (2 : F) = 0 by decide,
    zero_smul, add_zero]

/-- At one edge of the square, vanishing modulo four gives the equation
for the linear correction to the kernel vector. -/
theorem edge (π : Y →+ Z)
    (cancel : ∀ u v, (4 : ℕ) • u = (4 : ℕ) • v → π u = π v)
    (D L : X →+ Y) (x a : X) (r s : Y)
    (h₀ : D x = (4 : ℕ) • r)
    (h₁ : (D + (2 : ℕ) • L) (x + (2 : ℕ) • a) = (4 : ℕ) • s) :
    π (D a) = -π (L x) := by
  rw [← map_neg, ← reduce_even π (-(L x)) (s - r - L a)]
  apply cancel
  have h := congrArg (fun y : Y => (2 : ℕ) • y) h₁
  simp only [AddMonoidHom.add_apply, nsmul_apply, map_add,
    map_nsmul, h₀] at h
  apply sub_eq_zero.mp
  calc
    _ = (2 : ℕ) • ((4 : ℕ) • r + (2 : ℕ) • L x +
        (2 : ℕ) • (D a + (2 : ℕ) • L a)) -
        (2 : ℕ) • ((4 : ℕ) • s) := by abel
    _ = 0 := by rw [h, sub_self]

/-- Mixed residual before taking the test. The additional term D c
is the only dependence on the mixed coefficient of the chosen lift. -/
theorem square (π : Y →+ Z)
    (cancel : ∀ u v, (4 : ℕ) • u = (4 : ℕ) • v → π u = π v)
    (D L M N : X →+ Y) (x a b c : X) (r s t u : Y)
    (h₀ : D x = (4 : ℕ) • r)
    (h₁ : (D + (2 : ℕ) • L) (x + (2 : ℕ) • a) = (4 : ℕ) • s)
    (h₂ : (D + (2 : ℕ) • M) (x + (2 : ℕ) • b) = (4 : ℕ) • t)
    (h₃ : (D + (2 : ℕ) • L + (2 : ℕ) • M + (4 : ℕ) • N)
      (x + (2 : ℕ) • a + (2 : ℕ) • b + (4 : ℕ) • c) = (4 : ℕ) • u) :
    π (u - s - (t - r)) = π (N x + L b + M a + D c) := by
  rw [← reduce_even π (N x + L b + M a + D c)
    (L c + M c + N a + N b + (2 : ℕ) • N c)]
  apply cancel
  rw [smul_sub, smul_sub, smul_sub, ← h₀, ← h₁, ← h₂, ← h₃]
  simp only [AddMonoidHom.add_apply, nsmul_apply, map_add, map_nsmul]
  abel

variable {E U : Type*} [AddCommGroup E] [AddCommGroup U]
  [Module F U]

/-- At every parameter, the chosen elimination lift is unobstructed
modulo four. The output functional is fixed at all parameters. -/
structure Column (k : ℕ) (E U Z : Type*) [AddCommGroup E] [AddCommGroup U]
    [AddCommGroup Z] [Module F U] [Module F Z] (D : U →ₗ[F] Z)
    (test : Z →ₗ[F] F) (m : E → ℕ) where
  X : Type
  Y : Type
  [xGroup : AddCommGroup X]
  [yGroup : AddCommGroup Y]
  modX : X →+ U
  modY : Y →+ Z
  cancel : ∀ u v, (4 : ℕ) • u = (4 : ℕ) • v → modY u = modY v
  op : E → X →+ Y
  lift : E → X
  res : E → Y
  τ : Y →+ R (k+3)
  reduce_op : ∀ x, modY (op 0 x) = D (modX x)
  reduce_test : ∀ y, bit (low k (τ y)) = test (modY y)
  vanish : ∀ s, op s (lift s) = (4 : ℕ) • res s
  output : ∀ s, (2 : R (k+3)) * ↑(m s) = τ (op s (lift s))

attribute [local instance] Column.xGroup Column.yGroup

namespace Column

variable {k : ℕ} {D : U →ₗ[F] Z} {test : Z →ₗ[F] F} {m : E → ℕ}
  (P : Column k E U Z D test m)

include P in
theorem evaluate (s : E) :
    2 ∣ m s ∧ (↑(m s / 2) : F) = test (P.modY (P.res s)) := by
  rw [← P.reduce_test]
  apply recover
  have he := congrArg (low k) (P.output s)
  rwa [map_mul, map_ofNat, map_natCast, P.vanish, map_nsmul, map_nsmul] at he

/-- Separate expansions of the operator and the eliminated lift on
the square with edges g and h. -/
def Face (g h : E) (L M N : U →ₗ[F] Z) : Prop :=
  ∃ (l k n : P.X →+ P.Y) (a b c : P.X),
    (∀ x, P.modY (l x) = L (P.modX x)) ∧
    (∀ x, P.modY (k x) = M (P.modX x)) ∧
    (∀ x, P.modY (n x) = N (P.modX x)) ∧
    P.op g = P.op 0 + (2 : ℕ) • l ∧
    P.op h = P.op 0 + (2 : ℕ) • k ∧
    P.op (g+h) = P.op 0 + (2 : ℕ) • l + (2 : ℕ) • k + (4 : ℕ) • n ∧
    P.lift g = P.lift 0 + (2 : ℕ) • a ∧
    P.lift h = P.lift 0 + (2 : ℕ) • b ∧
    P.lift (g+h) = P.lift 0 + (2 : ℕ) • a + (2 : ℕ) • b + (4 : ℕ) • c

/-- Equation `eq:obshess`, including both inhomogeneous equations.
No vanishing assumption is imposed on the kernel of the output row. -/
theorem obstruction (g h : E) (L M N : U →ₗ[F] Z)
    (hf : P.Face g h L M N) (kill : ∀ u, test (D u) = 0) :
    ∃ a b : U, D a = L (P.modX (P.lift 0)) ∧ D b = M (P.modX (P.lift 0)) ∧
      (↑(m (g+h) / 2) : F) - ↑(m g / 2) - (↑(m h / 2) - ↑(m 0 / 2)) =
        test (N (P.modX (P.lift 0)) + L b + M a) := by
  obtain ⟨l,k,n,a,b,c,hl,hk,hn,og,oh,ogh,xg,xh,xgh⟩ := hf
  have eg := P.vanish g
  have eh := P.vanish h
  have egh := P.vanish (g+h)
  rw [og,xg] at eg
  rw [oh,xh] at eh
  rw [ogh,xgh] at egh
  have neg (z : Z) : -z = z := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_smul F, show (2 : F) = 0 by decide, zero_smul]
  refine ⟨P.modX a, P.modX b, ?_, ?_, ?_⟩
  · simpa only [P.reduce_op, hl, neg] using
      edge P.modY P.cancel _ _ _ _ _ _ (P.vanish 0) eg
  · simpa only [P.reduce_op, hk, neg] using
      edge P.modY P.cancel _ _ _ _ _ _ (P.vanish 0) eh
  have ec := square P.modY P.cancel _ _ _ _ _ _ _ _ _ _ _ _ (P.vanish 0) eg eh egh
  rw [(P.evaluate _).2, (P.evaluate _).2, (P.evaluate _).2, (P.evaluate _).2,
    ← map_sub, ← map_sub, ← map_sub, ← map_sub, ← map_sub, ← map_sub, ec]
  simp only [map_add, P.reduce_op, hn, hl, hk, kill, add_zero]

end Column
end Nilsson.Hessian
