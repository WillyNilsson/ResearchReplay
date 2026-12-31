import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# OddConjugation

Formal components of Section 9 ("A free exterior algebra on every active sector").

* `conjugation_identity`: the coordinate change `J^{-q}` on the grade `q` piece
  (modelled abstractly: `M q` plays the role of `T ⊗ H^q(E)`, `J q` the role of
  `J ⊗ id`, `C v q` the role of `id ⊗ (v ∪ ·)`, and `hC` records that these
  commute).  The derivation `∂_v = (J ⊗ id) ∘ (id ⊗ v∪)` is conjugated to plain
  cup multiplication by `v`, simultaneously for all `v`, since
  `J^{-(q+1)} J J^q = 1`.  Integer powers are genuine `zpow` in the group of
  linear automorphisms.
* `sum_mul_self_eq_zero`: a finite sum of pairwise anticommuting square-zero
  elements of a (noncommutative) ring squares to zero (proved by Finset induction).
* `homotopy_identity`: an odd homotopy contracting one summand and
  anticommuting (graded signs already built in) with the others contracts the sum.
* `range_eq_ker_of_homotopy`: hence image equals kernel for the total
  differential on the sector.

The geometric inputs (Künneth decomposition, algebraicity of projectors) are
outside the scope; they enter only through the abstract hypotheses above.
-/

namespace OddConjugation

theorem mul_apply' {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f g : M ≃ₗ[R] M) (x : M) : (f * g) x = f (g x) := rfl

theorem one_apply' {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x : M) : (1 : M ≃ₗ[R] M) x = x := rfl

theorem zpow_conj_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : M ≃ₗ[R] M) (q : ℕ) :
    A ^ (-((q : ℤ) + 1)) * A * A ^ (q : ℤ) = 1 := by
  calc A ^ (-((q : ℤ) + 1)) * A * A ^ (q : ℤ)
      = A ^ (-((q : ℤ) + 1)) * A ^ (1 : ℤ) * A ^ (q : ℤ) := by rw [zpow_one]
    _ = A ^ (-((q : ℤ) + 1) + 1 + (q : ℤ)) := by rw [zpow_add, zpow_add]
    _ = 1 := by rw [show -((q : ℤ) + 1) + 1 + (q : ℤ) = 0 by ring, zpow_zero]

-- Scope: Section 9 conjugation. Conjugating ∂_v = J ∘ (v∪) on grade q by
-- J^{-q} (independent of v) yields cup multiplication by v, for every v.
theorem conjugation_identity {R : Type*} [CommRing R] {W : Type*}
    (M : ℕ → Type*) [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (J : ∀ q, M q ≃ₗ[R] M q) (C : W → ∀ q, M q →ₗ[R] M (q + 1))
    (hC : ∀ v q x, C v q (J q x) = J (q + 1) (C v q x)) (v : W) (q : ℕ) :
    ((J (q + 1) ^ (-((q : ℤ) + 1)) : M (q + 1) ≃ₗ[R] M (q + 1)) :
        M (q + 1) →ₗ[R] M (q + 1)) ∘ₗ
      (((J (q + 1) : M (q + 1) →ₗ[R] M (q + 1)) ∘ₗ C v q) ∘ₗ
        ((J q ^ (q : ℤ) : M q ≃ₗ[R] M q) : M q →ₗ[R] M q)) = C v q := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have key : ∀ n : ℕ, ∀ y, C v q ((J q ^ n) y) = (J (q + 1) ^ n) (C v q y) := by
    intro n
    induction n with
    | zero => intro y; rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      intro y
      rw [pow_succ, pow_succ, mul_apply', mul_apply', ih, hC]
  rw [zpow_natCast, key, ← zpow_natCast]
  have h1 := zpow_conj_one (J (q + 1)) q
  have h2 : (J (q + 1) ^ (-((q : ℤ) + 1)) * J (q + 1) * J (q + 1) ^ (q : ℤ))
      (C v q x) = (1 : M (q + 1) ≃ₗ[R] M (q + 1)) (C v q x) := by rw [h1]
  rw [mul_apply', mul_apply', one_apply'] at h2
  exact h2

-- Scope: pairwise anticommuting square-zero elements have square-zero sum.
theorem sum_mul_self_eq_zero {A : Type*} [Ring A] {ι : Type*} (s : Finset ι)
    (f : ι → A) (hsq : ∀ i ∈ s, f i * f i = 0)
    (hanti : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j + f j * f i = 0) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = 0 := by
  classical
  revert hsq hanti
  induction s using Finset.induction_on
  · intro _ _; simp
  · rename_i a s ha ih
    intro hsq hanti
    rw [Finset.sum_insert ha]
    have hs := ih (fun i hi => hsq i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hanti i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)
    have ha2 := hsq a (Finset.mem_insert_self a s)
    have hcross : f a * (∑ i ∈ s, f i) + (∑ i ∈ s, f i) * f a = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i hi
      apply hanti a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
      intro h
      exact ha (by rw [h]; exact hi)
    calc (f a + ∑ i ∈ s, f i) * (f a + ∑ i ∈ s, f i)
        = f a * f a + (f a * (∑ i ∈ s, f i) + (∑ i ∈ s, f i) * f a)
          + (∑ i ∈ s, f i) * (∑ i ∈ s, f i) := by noncomm_ring
      _ = 0 := by rw [ha2, hcross, hs, add_zero, add_zero]

-- Scope: odd homotopy contracting factor k, anticommuting with other summands.
theorem homotopy_identity {A : Type*} [Ring A] {ι : Type*} (s : Finset ι)
    (d : ι → A) (h : A) (k : ι) (hk : k ∈ s)
    (hcontract : h * d k + d k * h = 1)
    (hsuper : ∀ i ∈ s, i ≠ k → h * d i + d i * h = 0) :
    h * (∑ i ∈ s, d i) + (∑ i ∈ s, d i) * h = 1 := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.sum_eq_single k]
  · exact hcontract
  · intro i hi hik; exact hsuper i hi hik
  · intro hk'; exact absurd hk hk'

-- Scope: in the sector, the total differential (sum over positions) has
-- image equal to kernel, given anticommuting square-zero components and a
-- contracting odd homotopy for one factor supercommuting with the others.
theorem range_eq_ker_of_homotopy {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {ι : Type*} (s : Finset ι) (d : ι → Module.End R M)
    (h : Module.End R M) (k : ι) (hk : k ∈ s)
    (hsq : ∀ i ∈ s, d i * d i = 0)
    (hanti : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i * d j + d j * d i = 0)
    (hcontract : h * d k + d k * h = 1)
    (hsuper : ∀ i ∈ s, i ≠ k → h * d i + d i * h = 0) :
    LinearMap.range (∑ i ∈ s, d i) = LinearMap.ker (∑ i ∈ s, d i) := by
  have hD2 : (∑ i ∈ s, d i) * (∑ i ∈ s, d i) = 0 :=
    sum_mul_self_eq_zero s d hsq hanti
  have hH : h * (∑ i ∈ s, d i) + (∑ i ∈ s, d i) * h = 1 :=
    homotopy_identity s d h k hk hcontract hsuper
  generalize (∑ i ∈ s, d i) = D at hD2 hH ⊢
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    rw [LinearMap.mem_ker]
    have e : D (D y) = (0 : Module.End R M) y := LinearMap.congr_fun hD2 y
    rw [e, LinearMap.zero_apply]
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have e : h (D x) + D (h x) = (1 : Module.End R M) x := LinearMap.congr_fun hH x
    rw [hx, map_zero, zero_add] at e
    exact ⟨h x, e⟩

end OddConjugation

#print axioms OddConjugation.conjugation_identity
#print axioms OddConjugation.sum_mul_self_eq_zero
#print axioms OddConjugation.homotopy_identity
#print axioms OddConjugation.range_eq_ker_of_homotopy
