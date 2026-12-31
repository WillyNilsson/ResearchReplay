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
# JLMixedCovariance

Spectral pruning and the mixture bound used in the step
"Spread and large Hilbertian subspaces" of the JL manuscript.

* `count_large`: nonnegative eigenvalues with trace `≤ D²` have at most
  `4D²/τ²` of them exceeding `τ²/4`.
* `count_two`, `count_two_total`: two covariance forms per step lose at
  most `8D²/τ²` directions per step, and `m * (8D²/τ²)` in total.
* `bessel_double`: the orthogonal-sum (Bessel) bound for a doubly
  indexed orthonormal family, proved directly from the inner product.
* `mixture_bound`: if each step's covariance is a high spectral part on
  directions that are orthonormal across all steps (eigenvalues `≤ D²`)
  plus a remainder `≤ τ²/4` on unit vectors, the uniform mixture is
  `≤ τ²/4 + D²/m` on unit vectors.
* `mixture_le_tau_sq`: with `m ≥ 4D²/τ²` this gives the bound `≤ τ²`.
-/

namespace JLMixedCovariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spectral pruning: count of large eigenvalues. -/
theorem count_large {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (D τ : ℝ) (hτ : 0 < τ)
    (h0 : ∀ i ∈ s, 0 ≤ lam i) (htr : ∑ i ∈ s, lam i ≤ D ^ 2) :
    ((s.filter (fun i => τ ^ 2 / 4 < lam i)).card : ℝ) ≤ 4 * D ^ 2 / τ ^ 2 := by
  have hτ2 : 0 < τ ^ 2 := pow_pos hτ 2
  have h1 : ∑ i ∈ s.filter (fun i => τ ^ 2 / 4 < lam i), τ ^ 2 / 4
      ≤ ∑ i ∈ s.filter (fun i => τ ^ 2 / 4 < lam i), lam i :=
    Finset.sum_le_sum (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
  have h2 : ∑ i ∈ s.filter (fun i => τ ^ 2 / 4 < lam i), lam i ≤ ∑ i ∈ s, lam i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => h0 i hi)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  rw [le_div_iff₀ hτ2]
  linarith

/-- Two covariance forms per step: at most `8D²/τ²` directions removed. -/
theorem count_two {ι κ : Type*} (s : Finset ι) (t : Finset κ) (lam : ι → ℝ) (mu : κ → ℝ)
    (D τ : ℝ) (hτ : 0 < τ)
    (h0 : ∀ i ∈ s, 0 ≤ lam i) (htr : ∑ i ∈ s, lam i ≤ D ^ 2)
    (h0' : ∀ i ∈ t, 0 ≤ mu i) (htr' : ∑ i ∈ t, mu i ≤ D ^ 2) :
    ((s.filter (fun i => τ ^ 2 / 4 < lam i)).card : ℝ)
      + ((t.filter (fun i => τ ^ 2 / 4 < mu i)).card : ℝ) ≤ 8 * D ^ 2 / τ ^ 2 := by
  have a := count_large s lam D τ hτ h0 htr
  have b := count_large t mu D τ hτ h0' htr'
  have : 8 * D ^ 2 / τ ^ 2 = 4 * D ^ 2 / τ ^ 2 + 4 * D ^ 2 / τ ^ 2 := by ring
  rw [this]
  linarith

/-- Total loss over `m` steps with two forms per step. -/
theorem count_two_total {ι κ : Type*} (m : ℕ) (s : Fin m → Finset ι) (t : Fin m → Finset κ)
    (lam : Fin m → ι → ℝ) (mu : Fin m → κ → ℝ) (D τ : ℝ) (hτ : 0 < τ)
    (h0 : ∀ j, ∀ i ∈ s j, 0 ≤ lam j i) (htr : ∀ j, ∑ i ∈ s j, lam j i ≤ D ^ 2)
    (h0' : ∀ j, ∀ i ∈ t j, 0 ≤ mu j i) (htr' : ∀ j, ∑ i ∈ t j, mu j i ≤ D ^ 2) :
    ∑ j : Fin m, (((s j).filter (fun i => τ ^ 2 / 4 < lam j i)).card
      + ((t j).filter (fun i => τ ^ 2 / 4 < mu j i)).card : ℝ)
      ≤ (m : ℝ) * (8 * D ^ 2 / τ ^ 2) := by
  calc _ ≤ ∑ _j : Fin m, 8 * D ^ 2 / τ ^ 2 :=
        Finset.sum_le_sum (fun j _ =>
          count_two (s j) (t j) (lam j) (mu j) D τ hτ (h0 j) (htr j) (h0' j) (htr' j))
    _ = (m : ℝ) * (8 * D ^ 2 / τ ^ 2) := by simp

/-- Orthogonal-sum (Bessel) bound for a doubly indexed orthonormal family. -/
theorem bessel_double {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (T : κ → Finset ι) (e : κ → ι → E)
    (he : ∀ j i j' i', i ∈ T j → i' ∈ T j' →
      @inner ℝ _ _ (e j i) (e j' i') = if j = j' ∧ i = i' then 1 else 0)
    (x : E) :
    ∑ j, ∑ i ∈ T j, (@inner ℝ _ _ (e j i) x) ^ 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y : E, y = ∑ j, ∑ i ∈ T j, (@inner ℝ _ _ (e j i) x) • e j i :=
    ⟨_, rfl⟩
  have key : ∀ j i, i ∈ T j → @inner ℝ _ _ (e j i) y = @inner ℝ _ _ (e j i) x := by
    intro j i hi
    rw [hy, inner_sum, Finset.sum_eq_single j]
    · rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_right, he j i j i hi hi]
        simp
      · intro i' hi' hne
        rw [real_inner_smul_right, he j i j i' hi hi']
        simp [Ne.symm hne]
      · intro h
        exact absurd hi h
    · intro j' _ hne
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro i' hi'
      rw [real_inner_smul_right, he j i j' i' hi hi']
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hgen : ∀ z : E, @inner ℝ _ _ y z
      = ∑ j, ∑ i ∈ T j, @inner ℝ _ _ (e j i) x * @inner ℝ _ _ (e j i) z := by
    intro z
    rw [hy, sum_inner]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [sum_inner]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [real_inner_smul_left]
  have hyx : @inner ℝ _ _ y x = ∑ j, ∑ i ∈ T j, (@inner ℝ _ _ (e j i) x) ^ 2 := by
    rw [hgen x]
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [sq]
  have hyy : @inner ℝ _ _ y y = ∑ j, ∑ i ∈ T j, (@inner ℝ _ _ (e j i) x) ^ 2 := by
    rw [hgen y]
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [key j i hi, sq]
  have h0 : 0 ≤ @inner ℝ _ _ (x - y) (x - y) := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at h0
  have hc := real_inner_comm x y
  rw [← real_inner_self_eq_norm_sq]
  linarith

/-- Mixture bound: uniform average of `m` covariance forms on unit vectors.
High spectral directions (eigenvalues `≤ D²`) are orthonormal across all steps
(pairwise orthogonal high spaces); remainders are `≤ τ²/4` on unit vectors. -/
theorem mixture_bound {ι : Type*} [DecidableEq ι] (m : ℕ) (hm : 0 < m) (D τ : ℝ)
    (T : Fin m → Finset ι) (e : Fin m → ι → E) (w : Fin m → ι → ℝ) (low : Fin m → E → ℝ)
    (he : ∀ j i j' i', i ∈ T j → i' ∈ T j' →
      @inner ℝ _ _ (e j i) (e j' i') = if j = j' ∧ i = i' then 1 else 0)
    (hw : ∀ j i, i ∈ T j → 0 ≤ w j i ∧ w j i ≤ D ^ 2)
    (hlow : ∀ j (z : E), ‖z‖ = 1 → low j z ≤ τ ^ 2 / 4) (x : E) (hx : ‖x‖ = 1) :
    (∑ j : Fin m, (∑ i ∈ T j, w j i * (@inner ℝ _ _ (e j i) x) ^ 2 + low j x)) / m
      ≤ τ ^ 2 / 4 + D ^ 2 / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Finset.sum_add_distrib]
  have hA : ∑ j : Fin m, ∑ i ∈ T j, w j i * (@inner ℝ _ _ (e j i) x) ^ 2 ≤ D ^ 2 := by
    calc _ ≤ ∑ j : Fin m, ∑ i ∈ T j, D ^ 2 * (@inner ℝ _ _ (e j i) x) ^ 2 :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i hi =>
            mul_le_mul_of_nonneg_right (hw j i hi).2 (sq_nonneg _)))
      _ = D ^ 2 * ∑ j : Fin m, ∑ i ∈ T j, (@inner ℝ _ _ (e j i) x) ^ 2 := by
          simp only [Finset.mul_sum]
      _ ≤ D ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (bessel_double T e he x) (sq_nonneg D)
      _ = D ^ 2 := by rw [hx]; ring
  have hB : ∑ j : Fin m, low j x ≤ (m : ℝ) * (τ ^ 2 / 4) := by
    calc _ ≤ ∑ _j : Fin m, τ ^ 2 / 4 := Finset.sum_le_sum (fun j _ => hlow j x hx)
      _ = (m : ℝ) * (τ ^ 2 / 4) := by simp
  revert hA hB
  generalize (∑ j : Fin m, ∑ i ∈ T j, w j i * (@inner ℝ _ _ (e j i) x) ^ 2) = A
  generalize (∑ j : Fin m, low j x) = B
  intro hA hB
  rw [add_div]
  have h1 : A / m ≤ D ^ 2 / m := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hA (inv_nonneg.mpr hm'.le)
  have h2 : B / m ≤ τ ^ 2 / 4 := by
    rw [div_le_iff₀ hm']
    linarith
  linarith

/-- With `m ≥ 4D²/τ²` the mixture constant satisfies `τ²/4 + D²/m ≤ τ²`. -/
theorem mixture_const (m : ℕ) (hm : 0 < m) (D τ : ℝ) (hτ : 0 < τ)
    (hmge : 4 * D ^ 2 / τ ^ 2 ≤ (m : ℝ)) :
    τ ^ 2 / 4 + D ^ 2 / m ≤ τ ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ2 : 0 < τ ^ 2 := pow_pos hτ 2
  rw [div_le_iff₀ hτ2] at hmge
  have h : D ^ 2 / m ≤ τ ^ 2 / 4 := by
    rw [div_le_iff₀ hm']
    linarith
  linarith

/-- Combined: averaged covariance is `≤ τ²` on unit vectors when `m ≥ 4D²/τ²`. -/
theorem mixture_le_tau_sq {ι : Type*} [DecidableEq ι] (m : ℕ) (hm : 0 < m) (D τ : ℝ)
    (hτ : 0 < τ) (hmge : 4 * D ^ 2 / τ ^ 2 ≤ (m : ℝ))
    (T : Fin m → Finset ι) (e : Fin m → ι → E) (w : Fin m → ι → ℝ) (low : Fin m → E → ℝ)
    (he : ∀ j i j' i', i ∈ T j → i' ∈ T j' →
      @inner ℝ _ _ (e j i) (e j' i') = if j = j' ∧ i = i' then 1 else 0)
    (hw : ∀ j i, i ∈ T j → 0 ≤ w j i ∧ w j i ≤ D ^ 2)
    (hlow : ∀ j (z : E), ‖z‖ = 1 → low j z ≤ τ ^ 2 / 4) (x : E) (hx : ‖x‖ = 1) :
    (∑ j : Fin m, (∑ i ∈ T j, w j i * (@inner ℝ _ _ (e j i) x) ^ 2 + low j x)) / m
      ≤ τ ^ 2 :=
  le_trans (mixture_bound m hm D τ T e w low he hw hlow x hx)
    (mixture_const m hm D τ hτ hmge)

end JLMixedCovariance

#print axioms JLMixedCovariance.count_large
#print axioms JLMixedCovariance.count_two
#print axioms JLMixedCovariance.count_two_total
#print axioms JLMixedCovariance.bessel_double
#print axioms JLMixedCovariance.mixture_bound
#print axioms JLMixedCovariance.mixture_const
#print axioms JLMixedCovariance.mixture_le_tau_sq
