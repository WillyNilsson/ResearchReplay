import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace CrossingComparison
variable {ι : Type}

/-! Quantitative arithmetic for the comparison of three crossing conditions.
The input W is an arbitrary real subspace. The finite network encodings
and passage to asymptotic rates are in the accompanying note. -/

def rational (x : ι → ℤ) : ι → ℚ := fun i => x i

/-- Rational span of the integral vectors within ε (entrywise) of W. -/
def nearSpan (W : Submodule ℝ (ι → ℝ)) (ε : ℝ) : Submodule ℚ (ι → ℚ) :=
  Submodule.span ℚ {y | ∃ z : ι → ℤ, rational z = y ∧
    ∃ v ∈ W, ∀ i, |(z i : ℝ) - v i| ≤ ε}

/-- A certificate at a single integer modulus q contributes just two generators. -/
theorem oneModulus {W : Submodule ℝ (ι → ℝ)} {x z : ι → ℤ}
    {q : ℕ} (hq : 0 < q) (hx : ∀ i, |(x i : ℝ)| ≤ 1) {u : ι → ℝ}
    (hu : u ∈ W) (h : ∀ i, |(x i : ℝ) - u i - q * z i| ≤ 1 / (q : ℝ)) :
    rational x ∈ nearSpan W (2 / q) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let r : ι → ℤ := fun i => x i - q * z i
  have hr : rational r ∈ nearSpan W (2 / q) := by
    refine Submodule.subset_span ⟨r, rfl, u, hu, fun i => ?_⟩
    simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [show (x i : ℝ) - q * z i - u i = x i - u i - q * z i by ring]
    exact (h i).trans (div_le_div_of_nonneg_right (by norm_num) hp.le)
  have hz : rational z ∈ nearSpan W (2 / q) := by
    refine Submodule.subset_span ⟨z, rfl, (-1 / (q : ℝ)) • u, W.smul_mem _ hu, fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, show (z i : ℝ) - (-1 / (q : ℝ)) * u i =
      ((x i : ℝ) - (x i - u i - q * z i)) / q by field_simp; ring,
      abs_div, abs_of_pos hp]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hp.le
    have le : 1 / (q : ℝ) ≤ 1 := (div_le_iff₀ hp).2 (by simpa)
    linarith [hx i, h i]
  have e : rational x = rational r + (q : ℚ) • rational z := by
    ext i
    simp [rational, r]
  rw [e]
  exact (nearSpan W _).add_mem hr ((nearSpan W _).smul_mem _ hz)

/-- Normalization of the dyadic table version of the crossing inequality. -/
theorem scaledModulus {W : Submodule ℝ (ι → ℝ)} {x z : ι → ℤ}
    {q : ℕ} (hq : 0 < q) (hx : ∀ i, |(x i : ℝ)| ≤ 1) {u : ι → ℝ}
    (hu : u ∈ W) (h : ∀ i, |(x i : ℝ) / q - u i - z i| ≤ 1 / (q : ℝ)^2) :
    rational x ∈ nearSpan W (2 / q) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  refine oneModulus (z := z) hq hx (W.smul_mem (q : ℝ) hu) (fun i => ?_)
  rw [Pi.smul_apply, smul_eq_mul, show (x i : ℝ) - q * u i - q * z i =
    q * ((x i : ℝ) / q - u i - z i) by field_simp, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (h i) hp.le).trans (by field_simp; exact le_rfl)

/-- Rounding scaled coefficients of an independent spanning subset costs at most
one ε per ambient coordinate. No coefficient bound is assumed. -/
theorem roundSpan [Fintype ι] {W : Submodule ℝ (ι → ℝ)} {x : ι → ℤ}
    {ε : ℝ} (hε : 0 ≤ ε) (hx : rational x ∈ nearSpan W ε) (s : ℝ) :
    ∃ (z : ι → ℤ) (v : ι → ℝ), v ∈ W ∧
      ∀ i, |s * (x i : ℝ) - v i - z i| ≤ Fintype.card ι * ε := by
  classical
  let G : Set (ι → ℚ) := {y | ∃ z : ι → ℤ, rational z = y ∧
    ∃ v ∈ W, ∀ i, |(z i : ℝ) - v i| ≤ ε}
  obtain ⟨B, sub, spanEq, ind⟩ := exists_linearIndependent ℚ G
  lift B to Finset (ι → ℚ) using ind.setFinite
  have size : B.card ≤ Fintype.card ι := by
    simpa using ind.finset_card_le_finrank
  have mem : rational x ∈ Submodule.span ℚ (↑B : Set (ι → ℚ)) := by
    rw [spanEq]
    exact hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.mp mem
  have hB (a : ↥B) : ∃ t : ι → ℤ, rational t = a.val ∧
      ∃ v ∈ W, ∀ i, |(t i : ℝ) - v i| ≤ ε := sub a.property
  choose t ht v hv gap using hB
  let b (a : ↥B) := s * (c a : ℝ)
  refine ⟨fun i => ∑ a, ⌊b a⌋ * t a i, ∑ a, Int.fract (b a) • v a,
    W.sum_mem fun a _ => W.smul_mem _ (hv a), fun i => ?_⟩
  have rep : ∑ a, b a * (t a i : ℝ) = s * x i := by
    have hc' := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc'
    have hq : ∑ a, c a * (t a i : ℚ) = (x i : ℚ) := by
      convert hc' using 1
      exact Finset.sum_congr rfl fun a _ => congrArg (c a * ·) (congrFun (ht a) i)
      rfl
    simp only [b, mul_assoc, ← Finset.mul_sum]
    exact congrArg (s * ·) (by exact_mod_cast hq)
  rw [← rep, Finset.sum_apply, Int.cast_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ε ?_).trans ?_)
  · intro a _
    rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, show b a * (t a i : ℝ) -
        Int.fract (b a) * v a i - ⌊b a⌋ * (t a i : ℝ) =
        Int.fract (b a) * ((t a i : ℝ) - v a i) by unfold Int.fract; ring,
        abs_mul, Int.abs_fract]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (gap a i)
  · simp only [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) hε


/-- Replace a real linear combination of bounded integral tables by coefficients
with denominator M, modulo integer vectors. The estimate is independent of
the original coefficient heights. -/
theorem quantize {J : Type} [Fintype J] (T : J → ι → ℤ) (a : J → ℝ)
    {B : ℝ} (hT : ∀ j i, |(T j i : ℝ)| ≤ B) {M : ℕ} (hm : 0 < M) :
    ∃ (b : J → ℤ) (z : ι → ℤ), (∀ j, 0 ≤ b j ∧ b j < M) ∧
    ∀ i, |(∑ j, a j * (T j i : ℝ)) - (∑ j, ((b j : ℝ) / M) * (T j i : ℝ)) - z i|
      ≤ Fintype.card J * (B / M) := by
  let b := fun j => ⌊(M : ℝ) * Int.fract (a j)⌋
  have hp : (0 : ℝ) < M := by exact_mod_cast hm
  refine ⟨b, fun i => ∑ j, ⌊a j⌋ * T j i, ?_, fun i => ?_⟩
  · intro j
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg hp.le (Int.fract_nonneg _)), ?_⟩
    exact Int.floor_lt.mpr (by push_cast; exact mul_lt_of_lt_one_right hp (Int.fract_lt_one _))
  · rw [Int.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have key (j : J) : |a j * (T j i : ℝ) - b j / (M : ℝ) * T j i - ↑(⌊a j⌋ * T j i)| ≤ B / M := by
      rw [Int.cast_mul, show a j * (T j i : ℝ) - b j / (M : ℝ) * T j i - ⌊a j⌋ * (T j i : ℝ) =
          Int.fract ((M : ℝ) * Int.fract (a j)) * T j i / M by
            rw [Int.fract, ← show (b j : ℝ) = ↑⌊(M : ℝ) * Int.fract (a j)⌋ from rfl, Int.fract]
            field_simp
            ring,
          abs_div, abs_of_pos hp, abs_mul, Int.abs_fract]
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (hT j i)) hp.le
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => key j)


/-- The arithmetic converse for a finite collection of integral generators.
Here q will be the requested modulus and M the dyadic grid size. -/
theorem finiteConverse [Fintype ι] {J : Type} [Fintype J] (T : J → ι → ℤ)
    {B : ℝ} (hT : ∀ j i, |(T j i : ℝ)| ≤ B) {x : ι → ℤ} {ε : ℝ} (hε : 0 ≤ ε)
    (hx : rational x ∈ nearSpan
      (Submodule.span ℝ (Set.range fun j => fun i => (T j i : ℝ))) ε)
    (q : ℕ) {M : ℕ} (hm : 0 < M) :
    ∃ (b : J → ℤ) (z : ι → ℤ), (∀ j, 0 ≤ b j ∧ b j < M) ∧
    ∀ i, |(x i : ℝ) / q - (∑ j, (b j : ℝ) / M * T j i) - z i|
      ≤ Fintype.card ι * ε + Fintype.card J * (B / M) := by
  obtain ⟨z, v, hv, err⟩ := roundSpan hε hx (1 / (q : ℝ))
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  obtain ⟨b, u, hb, bound⟩ := quantize T a hT hm
  refine ⟨b, fun i => z i + u i, hb, fun i => ?_⟩
  have ha' := congrFun ha i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha'
  have step := bound i
  rw [ha'] at step
  have tri := abs_add_le (1 / (q : ℝ) * x i - v i - z i)
    (v i - (∑ j, (b j : ℝ) / M * T j i) - u i)
  rw [Int.cast_add, show (x i : ℝ) / q - (∑ j, (b j : ℝ) / M * T j i) -
      (z i + (u i : ℝ)) = 1 / (q : ℝ) * x i - v i - z i +
      (v i - (∑ j, (b j : ℝ) / M * T j i) - u i) by ring]
  exact tri.trans (add_le_add (err i) step)

#print axioms oneModulus
#print axioms scaledModulus
#print axioms roundSpan
#print axioms quantize
#print axioms finiteConverse
end CrossingComparison
