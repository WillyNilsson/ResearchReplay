module

public import Nilsson.LiftSquare
import Mathlib.Tactic.Ring

/-!
Weighted elimination for arbitrary additive cochain modules (§8.2).
Truncation happens in the scalar target of each test. The differential
may have infinitely many rows and columns.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction Weighted

variable {B J : Type*} [Fintype B] [DecidableEq B] [Fintype J] {n : ℕ}

def factor (n : ℕ) (u : F) : R n := 2 * ↑u.val

theorem factor_add (a b : F) :
    factor n (a+b) = factor n a + factor n b - factor n a * factor n b := by
  rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) a with rfl | rfl <;>
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) b with rfl | rfl <;>
    simp only [factor, zero_add, add_zero, twice, ZMod.val_zero, ZMod.val_one,
      Nat.cast_zero, Nat.cast_one] <;> ring

omit [Fintype B] [DecidableEq B] in
theorem factor_coordinate (i : B) : Good (fun x : Bits B => factor n (x i)) := by
  have h := Good.single n 1 (MvPolynomial.X i) (by simp)
  convert h using 1
  funext s
  simp only [term, pow_one, MvPolynomial.eval_X, liftBits, Int.cast_natCast, factor]

/-- Twice a linear bit has a weighted expansion. This accounts for
the products of twisting signs, including arbitrary parity functions. -/
theorem factor_good (χ : Bits B →ₗ[F] F) :
    Good (fun s => factor n (χ s)) := by
  let c (i : B) (s : Bits B) := s i * χ (Pi.single i 1)
  have he (s : Bits B) : χ s = ∑ i, c i s := by
    have hs : (∑ i, s i • (Pi.single i (1 : F) : Bits B)) = s := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = χ (∑ i, s i • (Pi.single i (1 : F) : Bits B)) := congrArg χ hs.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, c]
  simp only [he]
  have hw (I : Finset B) : Good (fun s => factor n (∑ i ∈ I, c i s)) := by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Good.const _
    | insert i I hi ih =>
      have h : Good (fun s => factor n (c i s)) := by
        rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) (χ (Pi.single i 1)) with e | e
        · simp only [c, e, mul_zero]; exact Good.const _
        · simp only [c, e, mul_one]; exact factor_coordinate i
      simp only [Finset.sum_insert hi, factor_add]
      exact (h.add ih).sub (h.mul ih)
  exact hw Finset.univ

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Group all rows with the same varying character. The signed
coefficient H includes the negative of the fixed sign. -/
def Signed (op : Bits B → X →+ Y) (σ : J → Bits B →ₗ[F] F) (H : J → X →+ Y) :=
  ∀ s, op s = op 0 + (2 : ℕ) • ∑ j, (σ j s).val • H j

theorem apply_sum (g : J → X →+ Y) (v : X) :
    (∑ j, g j) v = ∑ j, g j v := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, AddMonoidHom.add_apply, ih]

omit [Fintype B] [DecidableEq B] in
theorem Signed.two {op : Bits B → X →+ Y} {σ : J → Bits B →ₗ[F] F} {H : J → X →+ Y}
    (d : Signed op σ H) (s : Bits B) (u : X) :
    ∃ w, (op 0 - op s) u = (2 : ℕ) • w := by
  refine ⟨-((∑ j, (σ j s).val • H j) u), ?_⟩
  rw [d s, sub_add_cancel_left, AddMonoidHom.neg_apply, nsmul_apply, smul_neg]

/-- The weighted property is independent of a basis on the cochain group. -/
def Tested (n : ℕ) (v : Bits B → X) : Prop :=
  ∀ a : X →+ R n, Good (fun s => a (v s))

theorem Signed.apply {op : Bits B → X →+ Y} {σ : J → Bits B →ₗ[F] F} {H : J → X →+ Y}
    (d : Signed op σ H) {v : Bits B → X} (hv : Tested n v) :
    Tested n (fun s => op s (v s)) := by
  intro a
  have hv0 := hv (a.comp (op 0))
  have hs := Good.sum Finset.univ (fun j s => factor n (σ j s) * a (H j (v s)))
    (fun j _ => (factor_good (σ j)).mul (hv (a.comp (H j))))
  convert hv0.add hs using 1
  funext s
  dsimp only
  rw [d s]
  simp only [AddMonoidHom.add_apply, nsmul_apply, apply_sum, map_add, map_nsmul,
    map_sum, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum, factor, mul_assoc]
  rfl

namespace Column

attribute [local instance] Column.xGroup Column.yGroup

variable {U Z : Type*} [AddCommGroup U] [AddCommGroup Z] [Module F U] [Module F Z]
  {D : U →ₗ[F] Z} {test : Z →ₗ[F] F} {m : Bits B → ℕ}
  (P : Column n (Bits B) U Z D test m) (T : P.Elimination)

/-- One correction by the fixed inverse at the origin. -/
def delta (s : Bits B) := T.R.comp (P.op 0 - P.op s)

omit [Fintype B] [DecidableEq B] in
theorem fixed_point (s : Bits B) : P.lift s = P.lift 0 + delta P T s (P.lift s) := by
  rw [delta, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, map_sub,
    T.eliminated, sub_zero, ← correction P T, add_sub_cancel]

def approx : ℕ → Bits B → P.X
  | 0 => fun _ => 0
  | k+1 => fun s => P.lift 0 + delta P T s (approx k s)

variable {σ : J → Bits B →ₗ[F] F} {H : J → P.X →+ P.Y}

omit [Fintype B] [DecidableEq B] in
theorem error (d : Signed P.op σ H) (s : Bits B) (k : ℕ) :
    ∃ w, P.lift s - approx P T k s = (2^k : ℕ) • w := by
  induction k with
  | zero => exact ⟨P.lift s, by simp [approx]⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨z, hz⟩ := d.two s w
    refine ⟨T.R z, ?_⟩
    rw [approx, fixed_point P T s, add_sub_add_left_eq_sub, ← map_sub, hw, map_nsmul,
      delta, AddMonoidHom.comp_apply, hz, map_nsmul, smul_smul, pow_succ]

theorem approx_tested (d : Signed P.op σ H) (k : ℕ) : Tested (n+3) (approx P T k) := by
  induction k with
  | zero => intro a; exact Good.const (a 0)
  | succ k ih =>
    intro a
    have u := ih ((a.comp T.R).comp (P.op 0))
    have v := d.apply ih (a.comp T.R)
    simp only [approx, delta, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
      map_add, map_sub]
    exact (Good.const _).add (u.sub v)

/-- Exact weighted expansion of the eliminated lift at any requested
precision as seen by additive scalar tests. -/
theorem lift_tested (d : Signed P.op σ H) (T : P.Elimination) : Tested (n+3) P.lift := by
  intro a
  convert approx_tested P T d (n+3) a using 1
  funext s
  apply sub_eq_zero.mp
  obtain ⟨w, hw⟩ := error P T d s (n+3)
  rw [← map_sub, hw, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem good (d : Signed P.op σ H) (T : P.Elimination) :
    Good (fun s => (↑(2 * m s) : R (n+3))) := by
  convert d.apply (lift_tested P d T) P.τ using 1
  funext s
  rw [Nat.cast_mul, Nat.cast_ofNat, P.output]

end Column
end Nilsson.Hessian
