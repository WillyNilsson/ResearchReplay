import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MarkovSpectral

The triangular polynomial `∑_{i<n} (n-i) x^i` is nonnegative on `[-1,1]`.
We prove this by pairing successive terms of the geometric partial sums.
We also prove the identity `(1-x)^2 ∑_{i<n}(n-i)x^i = n-(n+1)x+x^(n+1)`.

The polynomial of the manuscript, `∑_{k=1}^{t-1}(t-k)x^{k-1}`, is `paperPoly x t`.

The deduction for the second moment separates two inputs, which are stated as
explicit hypotheses and are not proved here:
* stochastic input: the covariance formula
  `E|U_t g|^2 = t E|g|^2 - 2⟨b, p_t(P) b⟩`, which comes from reversibility;
* diagonalization: `P` is self-adjoint with spectrum in `[-1,1]`, and in an
  eigenbasis `⟨b, p_t(P) b⟩ = ∑_j β_j^2 p_t(λ_j)`.
-/

namespace MarkovSpectral

open Finset

/-- Geometric partial sum `∑_{i<k} x^i`. -/
noncomputable def geom (x : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, x ^ i

/-- Triangular polynomial `∑_{i<n} (n-i) x^i`. -/
noncomputable def tri (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((n : ℝ) - (i : ℝ)) * x ^ i

/-- The manuscript's polynomial `∑_{k=1}^{t-1} (t-k) x^{k-1}`, reindexed by `i = k-1`. -/
noncomputable def paperPoly (x : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (t - 1), ((t : ℝ) - ((i : ℝ) + 1)) * x ^ i

theorem geom_succ (x : ℝ) (k : ℕ) : geom x (k + 1) = geom x k + x ^ k := by
  unfold geom
  rw [Finset.sum_range_succ]

theorem geom_succ2 (x : ℝ) (k : ℕ) :
    geom x (k + 1 + 1) = 1 + x + x ^ 2 * geom x k := by
  induction k with
  | zero => simp [geom, Finset.sum_range_succ]
  | succ k ih =>
    have e1 : geom x (k + 1 + 1 + 1) = geom x (k + 1 + 1) + x ^ (k + 1 + 1) := by
      unfold geom
      rw [Finset.sum_range_succ]
    have e2 : geom x (k + 1) = geom x k + x ^ k := geom_succ x k
    rw [e1, e2, ih]
    ring

theorem geom_mul (x : ℝ) (k : ℕ) : (1 - x) * geom x k = 1 - x ^ k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom_succ, mul_add, ih]
    ring

/-- Pairing: `G_{k+2} = (1+x) + x^2 G_k`, so the geometric partial sums are nonnegative. -/
theorem geom_nonneg (x : ℝ) (hx1 : -1 ≤ x) (_hx2 : x ≤ 1) (k : ℕ) :
    0 ≤ geom x k := by
  have key : ∀ k : ℕ, 0 ≤ geom x k ∧ 0 ≤ geom x (k + 1) := by
    intro k
    induction k with
    | zero => constructor <;> simp [geom]
    | succ k ih =>
      obtain ⟨h0, h1⟩ := ih
      refine ⟨h1, ?_⟩
      rw [geom_succ2]
      have : 0 ≤ x ^ 2 * geom x k := mul_nonneg (sq_nonneg x) h0
      linarith
  exact (key k).1

theorem tri_succ (x : ℝ) (n : ℕ) : tri x (n + 1) = tri x n + geom x (n + 1) := by
  unfold tri geom
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => x ^ i)]
  have h : ∑ i ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - (i : ℝ)) * x ^ i
      = ∑ i ∈ Finset.range n, ((n : ℝ) - (i : ℝ)) * x ^ i
        + ∑ i ∈ Finset.range n, x ^ i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [h]
  push_cast
  ring

/-- The identity `(1-x)^2 ∑_{i<n}(n-i)x^i = n-(n+1)x+x^(n+1)`. -/
theorem tri_identity (x : ℝ) (n : ℕ) :
    (1 - x) ^ 2 * tri x n = (n : ℝ) - ((n : ℝ) + 1) * x + x ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [tri, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero,
      zero_add, pow_one]
    ring
  | succ n ih =>
    rw [tri_succ, mul_add, ih]
    have hg := geom_mul x (n + 1)
    have h2 : (1 - x) ^ 2 * geom x (n + 1) = (1 - x) * (1 - x ^ (n + 1)) := by
      rw [← hg]
      ring
    rw [h2]
    push_cast
    ring

/-- Scope: the triangular polynomial is nonnegative on `[-1,1]` for every `n`. -/
theorem tri_nonneg (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (n : ℕ) : 0 ≤ tri x n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri_succ]
    have := geom_nonneg x hx1 hx2 (n + 1)
    linarith

theorem paperPoly_eq (x : ℝ) (n : ℕ) : paperPoly x (n + 1) = tri x n := by
  unfold paperPoly tri
  rw [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

/-- Scope: the manuscript polynomial `∑_{k=1}^{t-1}(t-k)x^{k-1}` is nonnegative on `[-1,1]`
for every time `t`. -/
theorem paperPoly_nonneg (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (t : ℕ) :
    0 ≤ paperPoly x t := by
  cases t with
  | zero => simp [paperPoly]
  | succ n =>
    rw [paperPoly_eq]
    exact tri_nonneg x hx1 hx2 n

/-- Scope: this is the spectral deduction.
The hypotheses `hlam` and the form of the quadratic term encode the diagonalization: `P` is
self-adjoint with eigenvalues `lam j ∈ [-1,1]` and `⟨b,p_t(P)b⟩ = ∑ β_j^2 p_t(λ_j)`.
The hypothesis `hM` is the stochastic covariance formula `M = t D - 2⟨b, p_t(P) b⟩`, which
comes from reversibility. Neither input is proved here.
The conclusion is the second-moment bound `M ≤ t D`. -/
theorem second_moment_le {m : ℕ} (t : ℕ) (lam β : Fin m → ℝ)
    (hlam : ∀ j, -1 ≤ lam j ∧ lam j ≤ 1) (D M : ℝ)
    (hM : M = (t : ℝ) * D - 2 * ∑ j, β j ^ 2 * paperPoly (lam j) t) :
    M ≤ (t : ℝ) * D := by
  have hs : 0 ≤ ∑ j, β j ^ 2 * paperPoly (lam j) t :=
    Finset.sum_nonneg (fun j _ =>
      mul_nonneg (sq_nonneg (β j)) (paperPoly_nonneg (lam j) (hlam j).1 (hlam j).2 t))
  linarith

end MarkovSpectral

#print axioms MarkovSpectral.tri_identity
#print axioms MarkovSpectral.tri_nonneg
#print axioms MarkovSpectral.paperPoly_nonneg
#print axioms MarkovSpectral.second_moment_le
