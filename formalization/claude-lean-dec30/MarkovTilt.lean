import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MarkovTilt: the finite h-transform algebra ("Changing weights on paths")

Setting: a finite state space `ι` with
* starting masses `m`,
* jump rates `q`,
* killing rates `k`,
* total exit rates `λ_i = k_i + ∑_{j ≠ i} q_{ij}`,
* weights `h`, extra rates `τ`, and a symmetric tilt `z`.

The vector `v` is assumed to be strictly positive and to solve
`(λ_i + τ_i) v_i - ∑_{j≠i} q_{ij} z_{ij} v_j = h_i`.
Its existence and positivity are a stated input, as the task allows.

A finite path is encoded by a start state `i₀`, a holding time `t₀`, and a list of
jumps `(i_a, t_a)` for `a = 1..n`.
-/

namespace MarkovTilt

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total exit rate `λ_i = k_i + ∑_{j ≠ i} q_{ij}`. -/
noncomputable def lam (q : ι → ι → ℝ) (k : ι → ℝ) (i : ι) : ℝ :=
  k i + ∑ j ∈ univ.erase i, q i j

/-- `m'_i = m_i v_i^2`. -/
def mNew (m v : ι → ℝ) (i : ι) : ℝ := m i * v i ^ 2

/-- `q'_{ij} = q_{ij} z_{ij} v_j / v_i`. -/
noncomputable def qNew (q z : ι → ι → ℝ) (v : ι → ℝ) (i j : ι) : ℝ :=
  q i j * z i j * v j / v i

/-- `k'_i = h_i / v_i`. -/
noncomputable def kNew (h v : ι → ℝ) (i : ι) : ℝ := h i / v i

/-- Product of jump factors `J i_{a-1} i_a` and holding exponentials
`exp(-R_{i_a} t_a)` for `a = 1..n`. -/
noncomputable def jumpPart (J : ι → ι → ℝ) (R : ι → ℝ) : ι → List (ι × ℝ) → ℝ
  | _, [] => 1
  | i, (j, t) :: rest => J i j * Real.exp (-(R j * t)) * jumpPart J R j rest

/-- The last state `i_n` of a path. -/
def lastState : ι → List (ι × ℝ) → ι
  | i, [] => i
  | _, (j, _) :: rest => lastState j rest

/-- Path weight
`m0_{i₀} hf_{i₀} e^{-R_{i₀} t₀} ∏_{a} (J_{i_{a-1} i_a} e^{-R_{i_a} t_a}) hl_{i_n}`. -/
noncomputable def pathWeight (m0 hf hl : ι → ℝ) (J : ι → ι → ℝ) (R : ι → ℝ)
    (i₀ : ι) (t₀ : ℝ) (rest : List (ι × ℝ)) : ℝ :=
  m0 i₀ * hf i₀ * Real.exp (-(R i₀ * t₀)) * jumpPart J R i₀ rest * hl (lastState i₀ rest)

/-- New detailed balance: `m'_i q'_{ij} = m'_j q'_{ji}`. -/
theorem new_detailed_balance (m _k _h _τ v : ι → ℝ) (q z : ι → ι → ℝ)
    (hdb : ∀ i j, m i * q i j = m j * q j i)
    (hz : ∀ i j, z i j = z j i)
    (hv : ∀ i, 0 < v i) (i j : ι) :
    mNew m v i * qNew q z v i j = mNew m v j * qNew q z v j i := by
  have hvi : v i ≠ 0 := ne_of_gt (hv i)
  have hvj : v j ≠ 0 := ne_of_gt (hv j)
  unfold mNew qNew
  rw [hz i j]
  calc m i * v i ^ 2 * (q i j * z j i * v j / v i)
      = (m i * q i j) * z j i * v i * v j := by field_simp
    _ = (m j * q j i) * z j i * v i * v j := by rw [hdb i j]
    _ = m j * v j ^ 2 * (q j i * z j i * v i / v j) := by field_simp

/-- New exit rates: `k'_i + ∑_{j≠i} q'_{ij} = λ_i + τ_i`. -/
theorem new_exit_rates (k h τ v : ι → ℝ) (q z : ι → ι → ℝ)
    (hv : ∀ i, 0 < v i)
    (hsys : ∀ i, (lam q k i + τ i) * v i - ∑ j ∈ univ.erase i, q i j * z i j * v j = h i)
    (i : ι) :
    lam (qNew q z v) (kNew h v) i = lam q k i + τ i := by
  have hvi : v i ≠ 0 := ne_of_gt (hv i)
  have hs := hsys i
  unfold lam kNew qNew at *
  have hsum : ∑ j ∈ univ.erase i, q i j * z i j * v j / v i
      = (∑ j ∈ univ.erase i, q i j * z i j * v j) * (v i)⁻¹ := by
    rw [Finset.sum_mul]
    simp only [div_eq_mul_inv]
  rw [hsum, div_eq_mul_inv, ← add_mul, ← hs, sub_add_cancel, mul_assoc,
    mul_inv_cancel₀ hvi, mul_one]

/-- Telescoping of the jump ratios. -/
theorem telescope (q z : ι → ι → ℝ) (v : ι → ℝ) (hv : ∀ i, 0 < v i) (R : ι → ℝ)
    (rest : List (ι × ℝ)) : ∀ i : ι,
    v i * jumpPart (qNew q z v) R i rest
      = jumpPart (fun a b => q a b * z a b) R i rest * v (lastState i rest) := by
  induction rest with
  | nil => intro i; simp [jumpPart, lastState]
  | cons p rest ih =>
    intro i
    obtain ⟨j, t⟩ := p
    have hvi : v i ≠ 0 := ne_of_gt (hv i)
    have hq : v i * qNew q z v i j = q i j * z i j * v j := by
      unfold qNew; field_simp
    simp only [jumpPart, lastState]
    calc v i * (qNew q z v i j * Real.exp (-(R j * t)) * jumpPart (qNew q z v) R j rest)
        = (v i * qNew q z v i j) * Real.exp (-(R j * t))
            * jumpPart (qNew q z v) R j rest := by ring
      _ = q i j * z i j * Real.exp (-(R j * t))
            * (v j * jumpPart (qNew q z v) R j rest) := by rw [hq]; ring
      _ = _ := by rw [ih j]; ring

/- Scope: the full finite h-transform algebra of the subsection "Changing weights on
paths". Under detailed balance and symmetric tilt `z`, with a strictly positive
solution `v` of the displayed linear system (existence and positivity are a stated
input), the transformed walk `(m', q', k')` satisfies three things. First, it obeys
detailed balance. Second, it has exit rates `λ_i + τ_i`. Third, for every finite path,
the weight of the new killed walk equals the weight in (weightidentity), including the
first and last factors and all holding-time exponentials. Nonnegativity hypotheses are
included for faithfulness, even though the algebra does not need them. -/
theorem h_transform (m k h τ v : ι → ℝ) (q z : ι → ι → ℝ)
    (_hm : ∀ i, 0 < m i) (_hq : ∀ i j, 0 ≤ q i j) (_hk : ∀ i, 0 ≤ k i)
    (_hh : ∀ i, 0 ≤ h i) (_hτ : ∀ i, 0 ≤ τ i)
    (_hzpos : ∀ i j, 0 < z i j) (_hzle : ∀ i j, z i j ≤ 1)
    (hdb : ∀ i j, m i * q i j = m j * q j i)
    (hz : ∀ i j, z i j = z j i)
    (hv : ∀ i, 0 < v i)
    (hsys : ∀ i, (lam q k i + τ i) * v i - ∑ j ∈ univ.erase i, q i j * z i j * v j = h i) :
    (∀ i j, mNew m v i * qNew q z v i j = mNew m v j * qNew q z v j i) ∧
    (∀ i, lam (qNew q z v) (kNew h v) i = lam q k i + τ i) ∧
    (∀ (i₀ : ι) (t₀ : ℝ) (rest : List (ι × ℝ)),
      pathWeight (mNew m v) (kNew h v) (kNew h v) (qNew q z v)
          (lam (qNew q z v) (kNew h v)) i₀ t₀ rest
        = pathWeight m h h (fun a b => q a b * z a b) (fun a => lam q k a + τ a)
          i₀ t₀ rest) := by
  refine ⟨new_detailed_balance m k h τ v q z hdb hz hv,
    new_exit_rates k h τ v q z hv hsys, ?_⟩
  intro i₀ t₀ rest
  have hR : lam (qNew q z v) (kNew h v) = fun a => lam q k a + τ a :=
    funext (new_exit_rates k h τ v q z hv hsys)
  rw [hR]
  have ht := telescope q z v hv (fun a => lam q k a + τ a) rest i₀
  unfold pathWeight mNew kNew
  have hv0 : v i₀ ≠ 0 := ne_of_gt (hv i₀)
  have hvL : v (lastState i₀ rest) ≠ 0 := ne_of_gt (hv _)
  calc m i₀ * v i₀ ^ 2 * (h i₀ / v i₀) * Real.exp (-((lam q k i₀ + τ i₀) * t₀))
          * jumpPart (qNew q z v) (fun a => lam q k a + τ a) i₀ rest
          * (h (lastState i₀ rest) / v (lastState i₀ rest))
      = m i₀ * h i₀ * Real.exp (-((lam q k i₀ + τ i₀) * t₀))
          * (v i₀ * jumpPart (qNew q z v) (fun a => lam q k a + τ a) i₀ rest)
          * h (lastState i₀ rest) / v (lastState i₀ rest) := by
        field_simp
    _ = m i₀ * h i₀ * Real.exp (-((lam q k i₀ + τ i₀) * t₀))
          * (jumpPart (fun a b => q a b * z a b) (fun a => lam q k a + τ a) i₀ rest
              * v (lastState i₀ rest))
          * h (lastState i₀ rest) / v (lastState i₀ rest) := by rw [ht]
    _ = m i₀ * h i₀ * Real.exp (-((lam q k i₀ + τ i₀) * t₀))
          * jumpPart (fun a b => q a b * z a b) (fun a => lam q k a + τ a) i₀ rest
          * h (lastState i₀ rest) := by
        field_simp

end MarkovTilt

#print axioms MarkovTilt.h_transform
