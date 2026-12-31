module

public import Nilsson.WallColumn
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! A positive real algebraic wall parameter and its image in the coefficient
field. The radicand is rational, computed entirely from the problem data. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall
open Polynomial

abbrev RealAlg := algebraicClosure ℚ ℝ

theorem root {q : ℚ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    ∃ t : RealAlg, 0 < (t : ℝ) ∧ t^n = (q : RealAlg) := by
  let t := (q:ℝ) ^ ((n:ℝ)⁻¹)
  have he : t^n = (q:ℝ) := Real.rpow_inv_natCast_pow (by exact_mod_cast hq.le) hn.ne'
  have ha : t ∈ algebraicClosure ℚ ℝ := by
    apply mem_algebraicClosure_iff.mpr
    refine ⟨X^n - C q,(monic_X_pow_sub_C _ hn.ne').ne_zero,?_⟩
    rw [map_sub,map_pow,aeval_X,aeval_C,he]
    exact sub_self _
  refine ⟨⟨t,ha⟩,Real.rpow_pos_of_pos (by exact_mod_cast hq) _,?_⟩
  apply Subtype.ext
  simpa using he

def radicand (m k r : ℕ) (V μ : ℚ) : ℚ :=
  μ * |column m k r (Fin.last r)| / (V * m.choose k)

theorem abs_column (m k r : ℕ) (h : k+r ≤ m) :
    |column m k r (Fin.last r)| = (-1:ℚ)^r * column m k r (Fin.last r) := by
  have he := abs_of_pos (signed_positive m k r h)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at he
  exact he

theorem parameter_pos (m k r : ℕ) (h : k+r ≤ m) {V μ : ℚ} (hV : 0 < V) (hμ : 0 < μ) :
    0 < radicand m k r V μ := by
  rw [radicand,abs_column m k r h]
  exact div_pos (mul_pos hμ (signed_positive m k r h))
    (mul_pos hV (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))

variable {K : Type*} [Field K] [CharZero K]

theorem parameter (m k r : ℕ) (h : k+r ≤ m) (hr : 0 < k+r)
    {V μ : ℚ} (hV : 0 < V) (hμ : 0 < μ) (φ : RealAlg →ₐ[ℚ] K) :
    ∃ t : RealAlg, 0 < (t : ℝ) ∧ t^(2*(k+r)) = (radicand m k r V μ : RealAlg) ∧
      φ t ≠ 0 ∧ (V:K) * (m.choose k : K) * (φ t)^(2*(k+r)) =
        ((-1:K)^r * μ) * (column m k r (Fin.last r) : K) := by
  obtain ⟨t,ht,he⟩ := root (parameter_pos m k r h hV hμ) (by omega : 0 < 2*(k+r))
  have hz : t ≠ 0 := fun h0 => ht.ne' (by rw [h0]; rfl)
  refine ⟨t,ht,he,fun h0 => hz (φ.injective (h0.trans (map_zero φ).symm)),?_⟩
  rw [← map_pow,he,map_ratCast]
  have hc : (m.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hh : V * (m.choose k : ℚ) * radicand m k r V μ =
      ((-1:ℚ)^r * μ) * column m k r (Fin.last r) := by
    rw [radicand,abs_column m k r h,mul_div_cancel₀ _ (mul_ne_zero hV.ne' hc)]
    ring
  simpa using congrArg (Rat.cast : ℚ → K) hh

end Nilsson.Wall
