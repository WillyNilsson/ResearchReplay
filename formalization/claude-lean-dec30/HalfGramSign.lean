import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# HalfGramSign

Coefficient form of the single-slot parity test (Section 4).

* `ι` indexes an orthonormal homogeneous basis `e_i` of `V`, with parity `p i`.
* `κ` indexes an orthonormal homogeneous basis of the residual slots, with parity `q u`.
* `C i u` is the coefficient of `e_i ⊗ f_u` in `y`. The hypothesis `hpar` says
  that `C i u = 0` unless the parities match, because the total parity is even.
* `σ_i = sgn (p i)` and `τ_u = sgn (q u)` are `±1`.

The integrated product kernel is `∑_u C i u * conj (C j u) * σ_j * τ_u`. The
residual Koszul sign is `τ_u`, or equivalently the crossing sign `(-1)^{p_j q_u}`.
Right insertion against `P(Je_j, e_k) = σ_j δ_{jk}` gives the operator `M ε`.
-/

namespace HalfGramSign

open ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The sign `(-1)^b` as a complex number. -/
def sgn (b : Bool) : ℂ := if b then -1 else 1

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> norm_num [sgn]

/-- The Gram matrix `M_{ij} = (v_i, v_j) = ∑_u C i u * conj (C j u)`. -/
def gram (C : ι → κ → ℂ) (i j : ι) : ℂ := ∑ u, C i u * conj (C j u)

/-- Residual Koszul signs cancel. With `τ_u` as the residual sign, the product
kernel is exactly the Gram matrix. -/
theorem koszul_cancel (C : ι → κ → ℂ) (p : ι → Bool) (q : κ → Bool)
    (hpar : ∀ i u, C i u ≠ 0 → p i = q u) (i j : ι) :
    ∑ u, C i u * conj (C j u) * sgn (p j) * sgn (q u) = gram C i j := by
  unfold gram
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hj : C j u = 0
  · simp [hj]
  · rw [hpar j u hj]
    linear_combination (C i u * conj (C j u)) * sgn_mul_self (q u)

/-- The same cancellation, written with the crossing sign `(-1)^{p_j q_u}`. -/
theorem koszul_cancel_crossing (C : ι → κ → ℂ) (p : ι → Bool) (q : κ → Bool)
    (hpar : ∀ i u, C i u ≠ 0 → p i = q u) (i j : ι) :
    ∑ u, C i u * conj (C j u) * sgn (p j) * sgn (p j && q u) = gram C i j := by
  unfold gram
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hj : C j u = 0
  · simp [hj]
  · rw [hpar j u hj, Bool.and_self]
    linear_combination (C i u * conj (C j u)) * sgn_mul_self (q u)

/-- The right-inserted operator `(M ε)_{ij} = M_{ij} σ_j`. -/
def rightOp (C : ι → κ → ℂ) (p : ι → Bool) (i j : ι) : ℂ := gram C i j * sgn (p j)

theorem rightOp_eq (C : ι → κ → ℂ) (p : ι → Bool) (i j : ι) :
    rightOp C p i j = ∑ u, C i u * conj (C j u) * sgn (p j) := by
  unfold rightOp gram
  rw [Finset.sum_mul]

/-- Right insertion against the pairing `P(Je_k, e_j) = σ_k δ_{kj}`. -/
theorem right_insertion [DecidableEq ι] (C : ι → κ → ℂ) (p : ι → Bool) (i j : ι) :
    ∑ k, gram C i k * (if k = j then sgn (p k) else 0) = rightOp C p i j := by
  simp [mul_ite, rightOp]

/-- The Gram matrix is block diagonal by parity, so it commutes with `ε`. -/
theorem gram_commute (C : ι → κ → ℂ) (p : ι → Bool) (q : κ → Bool)
    (hpar : ∀ i u, C i u ≠ 0 → p i = q u) (i j : ι) :
    gram C i j * sgn (p j) = sgn (p i) * gram C i j := by
  unfold gram
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hi : C i u = 0
  · simp [hi]
  by_cases hj : C j u = 0
  · simp [hj]
  rw [show p j = p i by rw [hpar i u hi, hpar j u hj]]
  ring

/-- The Gram matrix as a matrix. -/
def gramMat (C : ι → κ → ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => gram C i j

/-- The parity sign matrix `ε`. -/
def sgnMat [DecidableEq ι] (p : ι → Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => sgn (p i)

theorem gramMat_mul_sgnMat_apply [DecidableEq ι] (C : ι → κ → ℂ) (p : ι → Bool)
    (i j : ι) : (gramMat C * sgnMat p) i j = rightOp C p i j := by
  simp only [sgnMat, Matrix.mul_diagonal, gramMat, Matrix.of_apply, rightOp]

/-- Matrix form of the commutation: `M ε = ε M`. -/
theorem gramMat_commute [DecidableEq ι] (C : ι → κ → ℂ) (p : ι → Bool) (q : κ → Bool)
    (hpar : ∀ i u, C i u ≠ 0 → p i = q u) :
    gramMat C * sgnMat p = sgnMat p * gramMat C := by
  ext i j
  simp only [sgnMat, Matrix.mul_diagonal, Matrix.diagonal_mul, gramMat, Matrix.of_apply]
  exact gram_commute C p q hpar i j

/-- Parity-corrected quadratic form `⟨x, (M ε) ε x⟩`. -/
def quadForm (C : ι → κ → ℂ) (p : ι → Bool) (x : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (x i) * rightOp C p i j * (sgn (p j) * x j)

/-- The parity-corrected quadratic form is a sum of squares. -/
theorem quadForm_eq (C : ι → κ → ℂ) (p : ι → Bool) (x : ι → ℂ) :
    quadForm C p x = ∑ u, (Complex.normSq (∑ i, conj (x i) * C i u) : ℂ) := by
  have step1 : ∀ i j, conj (x i) * rightOp C p i j * (sgn (p j) * x j)
      = ∑ u, conj (x i) * C i u * (x j * conj (C j u)) := by
    intro i j
    have hs := sgn_mul_self (p j)
    calc conj (x i) * rightOp C p i j * (sgn (p j) * x j)
        = conj (x i) * gram C i j * x j := by
          unfold rightOp
          linear_combination (conj (x i) * gram C i j * x j) * hs
      _ = ∑ u, conj (x i) * C i u * (x j * conj (C j u)) := by
          unfold gram
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ => by ring
  have step2 : ∀ u, (Complex.normSq (∑ i, conj (x i) * C i u) : ℂ)
      = ∑ i, ∑ j, conj (x i) * C i u * (x j * conj (C j u)) := by
    intro u
    rw [← Complex.mul_conj]
    simp only [map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_mul_sum]
  unfold quadForm
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => step1 i j]
  simp_rw [step2]
  calc ∑ i, ∑ j, ∑ u, conj (x i) * C i u * (x j * conj (C j u))
      = ∑ i, ∑ u, ∑ j, conj (x i) * C i u * (x j * conj (C j u)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ u, ∑ i, ∑ j, conj (x i) * C i u * (x j * conj (C j u)) := Finset.sum_comm

/-- Positivity: the corrected quadratic form is a nonnegative real number. -/
theorem quadForm_nonneg (C : ι → κ → ℂ) (p : ι → Bool) (x : ι → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ quadForm C p x = (r : ℂ) := by
  refine ⟨∑ u, Complex.normSq (∑ i, conj (x i) * C i u), ?_, ?_⟩
  · exact Finset.sum_nonneg fun u _ => Complex.normSq_nonneg _
  · rw [quadForm_eq]
    push_cast
    rfl

/-- Kernel of the parity-corrected Gram operator `x ↦ (M ε)(ε x)`. It consists
exactly of the `x` orthogonal to every coefficient column, as in `C C^*`. -/
theorem kernel_iff (C : ι → κ → ℂ) (p : ι → Bool) (x : ι → ℂ) :
    (∀ i, ∑ j, rightOp C p i j * (sgn (p j) * x j) = 0) ↔
      ∀ u, ∑ j, x j * conj (C j u) = 0 := by
  constructor
  · intro hker u
    have hQ : quadForm C p x = 0 := by
      unfold quadForm
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ∑ j, conj (x i) * rightOp C p i j * (sgn (p j) * x j)
          = conj (x i) * ∑ j, rightOp C p i j * (sgn (p j) * x j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hker i, mul_zero]
    have h1 := quadForm_eq C p x
    rw [hQ] at h1
    have hR : ∑ u, Complex.normSq (∑ i, conj (x i) * C i u) = 0 := by
      exact_mod_cast h1.symm
    have hu := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => Complex.normSq_nonneg (∑ i, conj (x i) * C i u))).1 hR u
      (Finset.mem_univ u)
    have hw : ∑ i, conj (x i) * C i u = 0 := Complex.normSq_eq_zero.1 hu
    rw [show ∑ j, x j * conj (C j u) = conj (∑ i, conj (x i) * C i u) by
      simp only [map_sum, map_mul, Complex.conj_conj], hw, map_zero]
  · intro h i
    have hterm : ∀ j, rightOp C p i j * (sgn (p j) * x j)
        = ∑ u, C i u * (x j * conj (C j u)) := by
      intro j
      have hs := sgn_mul_self (p j)
      calc rightOp C p i j * (sgn (p j) * x j) = gram C i j * x j := by
            unfold rightOp
            linear_combination (gram C i j * x j) * hs
        _ = ∑ u, C i u * (x j * conj (C j u)) := by
            unfold gram
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ => by ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_comm]
    exact Finset.sum_eq_zero fun u _ => by rw [← Finset.mul_sum, h u, mul_zero]

-- Scope: residual Koszul signs (τ_u form) cancel under the parity-match hypothesis.
#print axioms HalfGramSign.koszul_cancel
-- Scope: the same cancellation with the crossing sign (-1)^{p_j q_u}.
#print axioms HalfGramSign.koszul_cancel_crossing
-- Scope: right insertion yields ∑_u C i u conj(C j u) σ_j.
#print axioms HalfGramSign.right_insertion
-- Scope: M ε = ε M (block diagonal by parity).
#print axioms HalfGramSign.gramMat_commute
-- Scope: parity-corrected quadratic form is a sum of squares, hence nonnegative.
#print axioms HalfGramSign.quadForm_eq
#print axioms HalfGramSign.quadForm_nonneg
-- Scope: kernel of the corrected Gram operator via sum of squares.
#print axioms HalfGramSign.kernel_iff

end HalfGramSign
