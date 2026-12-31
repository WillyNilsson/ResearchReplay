import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MQTorus: direct metric cotype bound with ternary offsets

Ternary vectors `ε : ι → Fin 3` encode coefficients in `{-1, 0, 1}`
via `coef k = k - 1`. Here `n = Fintype.card ι`, and `U A e` is the
average of `A` over all `3 ^ n` ternary sums `∑ i, coef (ε i) • e i`.
-/

namespace MQTorus

open Finset

/-- Coefficient attached to `k : Fin 3`: `0 ↦ -1`, `1 ↦ 0`, `2 ↦ 1`. -/
def coef (k : Fin 3) : ℤ := (k.val : ℤ) - 1

variable {G : Type*} [AddCommGroup G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ternary sum `∑ i, ε_i e_i` with `ε_i ∈ {-1,0,1}`. -/
def ternarySum (e : ι → G) (ε : ι → Fin 3) : G := ∑ i, coef (ε i) • e i

/-- Average of `A` over all ternary sums (uniform over all `ε`). -/
noncomputable def U (A : G → ℝ) (e : ι → G) : ℝ :=
  (∑ ε : ι → Fin 3, A (ternarySum e ε)) / (3 : ℝ) ^ Fintype.card ι

theorem ternarySum_update (e : ι → G) (ε : ι → Fin 3) (j : ι) (k : Fin 3) :
    ternarySum e (Function.update ε j k)
      = coef k • e j + ∑ i ∈ Finset.univ.erase j, coef (ε i) • e i := by
  unfold ternarySum
  have h1 : coef (Function.update ε j k j) • e j = coef k • e j := by
    rw [Function.update_apply, if_pos rfl]
  have h2 : ∑ i ∈ Finset.univ.erase j, coef (Function.update ε j k i) • e i
      = ∑ i ∈ Finset.univ.erase j, coef (ε i) • e i :=
    Finset.sum_congr rfl (fun i hi => by
      rw [Function.update_apply, if_neg (Finset.ne_of_mem_erase hi)])
  rw [← h1, ← h2]
  exact (Finset.add_sum_erase Finset.univ
    (fun i => coef (Function.update ε j k i) • e i) (Finset.mem_univ j)).symm

theorem ternarySum_update_sub (e : ι → G) (ε : ι → Fin 3) (j : ι) :
    ternarySum e (Function.update ε j 2) - ternarySum e (Function.update ε j 1) = e j := by
  rw [ternarySum_update, ternarySum_update]
  have h2 : coef 2 = 1 := by decide
  have h1 : coef 1 = 0 := by decide
  rw [h2, h1]
  simp

/-- Shifting the `j`-th ternary entry by `k` is a bijection. -/
def shiftEquiv (j : ι) (k : Fin 3) : (ι → Fin 3) ≃ (ι → Fin 3) where
  toFun ε := Function.update ε j (ε j + k)
  invFun ε := Function.update ε j (ε j - k)
  left_inv ε := by simp
  right_inv ε := by simp

/-- Combinatorial averaging over all functions: summing over all three
values of the `j`-th entry and all `ε` counts each `ε` three times. -/
theorem sum_update_fin3 (g : (ι → Fin 3) → ℝ) (j : ι) :
    ∑ ε : ι → Fin 3, ∑ k : Fin 3, g (Function.update ε j k)
      = 3 * ∑ ε : ι → Fin 3, g ε := by
  have step1 : ∀ ε : ι → Fin 3, ∑ k : Fin 3, g (Function.update ε j k)
      = ∑ k : Fin 3, g (Function.update ε j (ε j + k)) := fun ε =>
    (Fintype.sum_equiv (Equiv.addLeft (ε j))
      (fun k => g (Function.update ε j (ε j + k)))
      (fun k => g (Function.update ε j k)) (fun k => rfl)).symm
  have step2 : ∀ k : Fin 3, ∑ ε : ι → Fin 3, g (Function.update ε j (ε j + k))
      = ∑ ε : ι → Fin 3, g ε := fun k =>
    Fintype.sum_equiv (shiftEquiv j k)
      (fun ε => g (Function.update ε j (ε j + k))) g (fun ε => rfl)
  calc ∑ ε : ι → Fin 3, ∑ k : Fin 3, g (Function.update ε j k)
      = ∑ ε : ι → Fin 3, ∑ k : Fin 3, g (Function.update ε j (ε j + k)) :=
        Finset.sum_congr rfl (fun ε _ => step1 ε)
    _ = ∑ k : Fin 3, ∑ ε : ι → Fin 3, g (Function.update ε j (ε j + k)) :=
        Finset.sum_comm
    _ = ∑ k : Fin 3, ∑ ε : ι → Fin 3, g ε :=
        Finset.sum_congr rfl (fun k _ => step2 k)
    _ = 3 * ∑ ε : ι → Fin 3, g ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

section Bound

variable (A : G → ℝ) (hnn : ∀ z, 0 ≤ A z) (hsymm : ∀ z, A (-z) = A z)
  (hsub : ∀ x y, A (x + y) ≤ A x + A y)

include hnn in
theorem U_nonneg (e : ι → G) : 0 ≤ U A e :=
  div_nonneg (Finset.sum_nonneg (fun ε _ => hnn _)) (pow_nonneg (by norm_num) _)

include hnn hsymm hsub in
/-- Unit step: `A(e_j) ≤ 3 U`. -/
theorem A_gen_le (e : ι → G) (j : ι) : A (e j) ≤ 3 * U A e := by
  have hpt : ∀ ε : ι → Fin 3,
      A (e j) ≤ ∑ k : Fin 3, A (ternarySum e (Function.update ε j k)) := by
    intro ε
    have hd := ternarySum_update_sub e ε j
    have h1 := hsub (ternarySum e (Function.update ε j 2))
      (-(ternarySum e (Function.update ε j 1)))
    rw [← sub_eq_add_neg, hd, hsymm] at h1
    rw [Fin.sum_univ_three]
    have := hnn (ternarySum e (Function.update ε j 0))
    linarith
  have hsum : ∑ _ε : ι → Fin 3, A (e j) ≤ 3 * ∑ ε : ι → Fin 3, A (ternarySum e ε) := by
    calc ∑ _ε : ι → Fin 3, A (e j)
        ≤ ∑ ε : ι → Fin 3, ∑ k : Fin 3, A (ternarySum e (Function.update ε j k)) :=
          Finset.sum_le_sum (fun ε _ => hpt ε)
      _ = 3 * ∑ ε : ι → Fin 3, A (ternarySum e ε) :=
          sum_update_fin3 (fun ε => A (ternarySum e ε)) j
  have hcard : ∑ _ε : ι → Fin 3, A (e j) = (3 : ℝ) ^ Fintype.card ι * A (e j) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow] <;> norm_num
  have hp : (0 : ℝ) < 3 ^ Fintype.card ι := pow_pos (by norm_num) _
  unfold U
  rw [mul_div_assoc', le_div_iff₀ hp]
  linarith [hsum, hcard]

include hsub in
theorem nsmul_succ_le (m : ℕ) (x : G) : A ((m + 1) • x) ≤ ((m : ℝ) + 1) * A x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul]
    have := hsub ((m + 1) • x) x
    push_cast
    linarith

include hnn hsymm hsub in
/-- Main bound (scope: abstract nonnegative symmetric subadditive `A` on an
additive commutative group, generators indexed by an `n`-element type):
`∑_j A(n • e_j) ≤ (2n)^2 · U`, with `U` the average of `A` over all
ternary sums with coefficients in `{-1,0,1}`. -/
theorem cotype_bound (e : ι → G) :
    ∑ j, A (Fintype.card ι • e j) ≤ (2 * (Fintype.card ι : ℝ)) ^ 2 * U A e := by
  have hU := U_nonneg A hnn e
  have hterm : ∀ j, A (Fintype.card ι • e j) ≤ (Fintype.card ι : ℝ) * (3 * U A e) := by
    intro j
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨Fintype.card ι - 1, by omega⟩
    rw [hm]
    have h1 := nsmul_succ_le A hsub m (e j)
    have h2 := A_gen_le A hnn hsymm hsub e j
    have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by
      have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hm0
    push_cast
    linarith
  have hn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  calc ∑ j, A (Fintype.card ι • e j)
      ≤ ∑ _j : ι, (Fintype.card ι : ℝ) * (3 * U A e) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (3 * U A e)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * (Fintype.card ι : ℝ)) ^ 2 * U A e := by
        nlinarith [mul_nonneg (mul_nonneg hn hn) hU]

end Bound

section Metric

variable [Fintype G] {S : Type*} (D : S → S → ℝ) (f : G → S)

/-- Uniform translation average `A(z) = E_x D(f x, f(x+z))`. -/
noncomputable def transAvg (z : G) : ℝ :=
  (∑ x, D (f x) (f (x + z))) / (Fintype.card G : ℝ)

theorem transAvg_nonneg (hD0 : ∀ a b, 0 ≤ D a b) (z : G) : 0 ≤ transAvg D f z :=
  div_nonneg (Finset.sum_nonneg (fun x _ => hD0 _ _)) (Nat.cast_nonneg _)

theorem transAvg_symm (hDs : ∀ a b, D a b = D b a) (z : G) :
    transAvg D f (-z) = transAvg D f z := by
  have h : ∑ x, D (f x) (f (x + z)) = ∑ x, D (f x) (f (x + -z)) :=
    Fintype.sum_equiv (Equiv.addRight z) (fun x => D (f x) (f (x + z)))
      (fun y => D (f y) (f (y + -z))) (fun x => by
        show D (f x) (f (x + z)) = D (f (x + z)) (f (x + z + -z))
        rw [add_neg_cancel_right, hDs])
  unfold transAvg
  rw [h]

theorem transAvg_subadd (hDt : ∀ a b c, D a c ≤ D a b + D b c) (y z : G) :
    transAvg D f (y + z) ≤ transAvg D f y + transAvg D f z := by
  have hre : ∑ x, D (f (x + y)) (f (x + y + z)) = ∑ x, D (f x) (f (x + z)) :=
    Fintype.sum_equiv (Equiv.addRight y) (fun x => D (f (x + y)) (f (x + y + z)))
      (fun x => D (f x) (f (x + z))) (fun x => rfl)
  have h : ∑ x, D (f x) (f (x + (y + z)))
      ≤ ∑ x, D (f x) (f (x + y)) + ∑ x, D (f x) (f (x + z)) := by
    rw [← hre, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← add_assoc]
    exact hDt _ _ _
  unfold transAvg
  rw [← add_div, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Scope: for a squared metric `D` (nonnegative, symmetric, satisfying the
triangle inequality — the "square triangle inequality" for `d_S^2`) and any
map `f : G → S` from a finite additive commutative group, the uniform
translation average satisfies the cotype bound with ternary offsets. -/
theorem metric_cotype_squared (hD0 : ∀ a b, 0 ≤ D a b) (hDs : ∀ a b, D a b = D b a)
    (hDt : ∀ a b c, D a c ≤ D a b + D b c) (e : ι → G) :
    ∑ j, transAvg D f (Fintype.card ι • e j)
      ≤ (2 * (Fintype.card ι : ℝ)) ^ 2 * U (transAvg D f) e :=
  cotype_bound (transAvg D f) (transAvg_nonneg D f hD0) (transAvg_symm D f hDs)
    (transAvg_subadd D f hDt) e

end Metric

end MQTorus

-- Abstract bound for nonnegative symmetric subadditive A.
#print axioms MQTorus.cotype_bound
-- Instance for uniform translation averages of a squared metric.
#print axioms MQTorus.metric_cotype_squared
