import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PairAveraging

The cyclic averaging step of Section 4 ("Over finite fields only one
eigenvector is needed per test"), stated for actual endomorphisms.

Setting: `F` is a linear automorphism of `U` over a field `K`, `A` an
endomorphism, `F^n` commutes with `A` (with `0 < n`), `F v = α • v` and
`A v = v`.  The normalized average `(1/n) ∑_{i<n} F^i A F^{-i}`, where
`F^{-i}` is written as `F.symm ^ i`, fixes `v` (needs characteristic zero
to invert `n`), commutes with `F`, and lies in any linear subspace of
`End K U` containing the conjugates `F^i A F^{-i}` for `i < n`.
-/

namespace PairAveraging

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]

/-- The conjugate `F^i A F^{-i}`, with `F^{-i}` written as `F.symm ^ i`. -/
def conjTerm (F : U ≃ₗ[K] U) (A : Module.End K U) (i : ℕ) : Module.End K U :=
  F.toLinearMap ^ i * A * F.symm.toLinearMap ^ i

/-- The normalized cyclic average `(1/n) ∑_{i<n} F^i A F^{-i}`. -/
def conjAvg (F : U ≃ₗ[K] U) (A : Module.End K U) (n : ℕ) : Module.End K U :=
  (n : K)⁻¹ • ∑ i ∈ Finset.range n, conjTerm F A i

lemma toLin_mul_symm (F : U ≃ₗ[K] U) :
    F.toLinearMap * F.symm.toLinearMap = 1 :=
  LinearMap.ext fun x => F.apply_symm_apply x

lemma symm_mul_toLin (F : U ≃ₗ[K] U) :
    F.symm.toLinearMap * F.toLinearMap = 1 :=
  LinearMap.ext fun x => F.symm_apply_apply x

lemma pow_mul_symm_pow (F : U ≃ₗ[K] U) (i : ℕ) :
    F.toLinearMap ^ i * F.symm.toLinearMap ^ i = 1 := by
  have hc : Commute F.toLinearMap F.symm.toLinearMap := by
    show F.toLinearMap * F.symm.toLinearMap = F.symm.toLinearMap * F.toLinearMap
    rw [toLin_mul_symm, symm_mul_toLin]
  rw [← hc.mul_pow, toLin_mul_symm, one_pow]

/-- The average fixes the common eigenvector `v`. -/
theorem conjAvg_apply_eq [CharZero K] (F : U ≃ₗ[K] U) (A : Module.End K U)
    {n : ℕ} (hn : 0 < n) {v : U} {α : K}
    (hFv : F v = α • v) (hAv : A v = v) :
    conjAvg F A n v = v := by
  have hSv : ∀ i, A ((F.symm.toLinearMap ^ i) v) = (F.symm.toLinearMap ^ i) v := by
    by_cases hv : v = 0
    · intro i
      rw [hv, map_zero, map_zero]
    · have hα : α ≠ 0 := by
        intro h
        apply hv
        apply F.injective
        rw [hFv, h, zero_smul, map_zero]
      have hS1 : F.symm.toLinearMap v = α⁻¹ • v := by
        show F.symm v = α⁻¹ • v
        apply F.injective
        rw [F.apply_symm_apply, map_smul, hFv, smul_smul, inv_mul_cancel₀ hα, one_smul]
      have hpw : ∀ i, (F.symm.toLinearMap ^ i) v = (α⁻¹) ^ i • v := by
        intro i
        induction i with
        | zero => rw [pow_zero, pow_zero, one_smul]; rfl
        | succ k ih =>
          rw [pow_succ' F.symm.toLinearMap k]
          show F.symm.toLinearMap ((F.symm.toLinearMap ^ k) v) = _
          rw [ih, map_smul, hS1, smul_smul, pow_succ]
      intro i
      rw [hpw i, map_smul, hAv]
  have key : ∀ i, conjTerm F A i v = v := by
    intro i
    calc conjTerm F A i v
        = (F.toLinearMap ^ i) (A ((F.symm.toLinearMap ^ i) v)) := rfl
      _ = (F.toLinearMap ^ i) ((F.symm.toLinearMap ^ i) v) := by rw [hSv i]
      _ = (F.toLinearMap ^ i * F.symm.toLinearMap ^ i) v := rfl
      _ = v := by rw [pow_mul_symm_pow]; rfl
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  unfold conjAvg
  rw [LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_congr rfl (fun i _ => key i), Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hn', one_smul]

/-- The average commutes with `F`, given that `F^n` commutes with `A`. -/
theorem conjAvg_comm (F : U ≃ₗ[K] U) (A : Module.End K U) (n : ℕ)
    (hcomm : F.toLinearMap ^ n * A = A * F.toLinearMap ^ n) :
    F.toLinearMap * conjAvg F A n = conjAvg F A n * F.toLinearMap := by
  have hstep : ∀ i, F.toLinearMap * conjTerm F A i
      = conjTerm F A (i + 1) * F.toLinearMap := by
    intro i
    unfold conjTerm
    calc F.toLinearMap * (F.toLinearMap ^ i * A * F.symm.toLinearMap ^ i)
        = F.toLinearMap * F.toLinearMap ^ i * A * F.symm.toLinearMap ^ i
            * (F.symm.toLinearMap * F.toLinearMap) := by
          rw [symm_mul_toLin, mul_one]; simp only [mul_assoc]
      _ = F.toLinearMap ^ (i + 1) * A * F.symm.toLinearMap ^ (i + 1)
            * F.toLinearMap := by
          rw [pow_succ' F.toLinearMap i, pow_succ F.symm.toLinearMap i]
          simp only [mul_assoc]
  have hlast : conjTerm F A n = conjTerm F A 0 := by
    unfold conjTerm
    rw [hcomm, mul_assoc, pow_mul_symm_pow, mul_one, pow_zero, pow_zero, one_mul, mul_one]
  have hsum : ∑ i ∈ Finset.range n, conjTerm F A (i + 1)
      = ∑ i ∈ Finset.range n, conjTerm F A i := by
    have h1 := Finset.sum_range_succ (conjTerm F A) n
    have h2 := Finset.sum_range_succ' (conjTerm F A) n
    rw [h1, hlast] at h2
    exact (add_right_cancel h2).symm
  unfold conjAvg
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  calc ∑ i ∈ Finset.range n, F.toLinearMap * conjTerm F A i
      = ∑ i ∈ Finset.range n, conjTerm F A (i + 1) * F.toLinearMap :=
        Finset.sum_congr rfl (fun i _ => hstep i)
    _ = (∑ i ∈ Finset.range n, conjTerm F A (i + 1)) * F.toLinearMap :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ i ∈ Finset.range n, conjTerm F A i) * F.toLinearMap := by rw [hsum]
    _ = ∑ i ∈ Finset.range n, conjTerm F A i * F.toLinearMap := Finset.sum_mul _ _ _

/-- The average lies in any linear subspace containing the conjugates. -/
theorem conjAvg_mem (F : U ≃ₗ[K] U) (A : Module.End K U) (n : ℕ)
    (E : Submodule K (Module.End K U))
    (hE : ∀ i < n, F.toLinearMap ^ i * A * F.symm.toLinearMap ^ i ∈ E) :
    conjAvg F A n ∈ E :=
  Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun i hi => hE i (Finset.mem_range.mp hi))

/-- Scope: the cyclic descent step of Section 4.  For `F` an automorphism,
`A` an endomorphism with `F^n A = A F^n`, `0 < n`, `F v = α v`, `A v = v`,
over a field of characteristic zero, the normalized average
`(1/n) ∑_{i<n} F^i A F^{-i}` fixes `v`, commutes with `F`, and belongs to
every subspace containing all the conjugates `F^i A F^{-i}`, `i < n`. -/
theorem cyclic_descent [CharZero K] (F : U ≃ₗ[K] U) (A : Module.End K U)
    {n : ℕ} (hn : 0 < n)
    (hcomm : F.toLinearMap ^ n * A = A * F.toLinearMap ^ n)
    {v : U} {α : K} (hFv : F v = α • v) (hAv : A v = v) :
    conjAvg F A n v = v ∧
    F.toLinearMap * conjAvg F A n = conjAvg F A n * F.toLinearMap ∧
    ∀ E : Submodule K (Module.End K U),
      (∀ i < n, F.toLinearMap ^ i * A * F.symm.toLinearMap ^ i ∈ E) →
      conjAvg F A n ∈ E :=
  ⟨conjAvg_apply_eq F A hn hFv hAv, conjAvg_comm F A n hcomm,
    fun E hE => conjAvg_mem F A n E hE⟩

end PairAveraging

#print axioms PairAveraging.cyclic_descent
