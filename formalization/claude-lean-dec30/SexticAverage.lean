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
# SexticAverage

Averaging projector for a finite-order endomorphism (supplying the projection used in §8).

Setting: `R` a commutative ring, `M` an `R`-module, `σ : Module.End R M` with `σ ^ p = 1`,
`0 < p`, and `u : R` an inverse of the scalar `p` (`u * p = 1`).
We set `B = u • ∑_{k<p} σ^k`.
-/

namespace SexticAverage

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The averaging operator `B = p⁻¹ ∑_{k<p} σ^k`, where `u` plays the role of `p⁻¹`. -/
def avg (σ : Module.End R M) (p : ℕ) (u : R) : Module.End R M :=
  u • ∑ k ∈ Finset.range p, σ ^ k

theorem avg_apply (σ : Module.End R M) (p : ℕ) (u : R) (x : M) :
    avg σ p u x = u • ∑ k ∈ Finset.range p, (σ ^ k) x := by
  show (u • ∑ k ∈ Finset.range p, σ ^ k) x = _
  rw [LinearMap.smul_apply, LinearMap.sum_apply]

theorem smul_nsmul_cancel {N : Type*} [AddCommGroup N] [Module R N]
    (p : ℕ) (u : R) (hu : u * (p : R) = 1) (v : N) : u • (p • v) = v := by
  have h : ((p : R)) • v = p • v := by rw [Nat.cast_smul_eq_nsmul]
  rw [← h, smul_smul, hu, one_smul]

theorem sum_shift (σ : Module.End R M) (p : ℕ) (hp : 0 < p) (hσ : σ ^ p = 1) :
    σ * ∑ k ∈ Finset.range p, σ ^ k = ∑ k ∈ Finset.range p, σ ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  rw [Finset.mul_sum]
  have h1 : ∀ k : ℕ, σ * σ ^ k = σ ^ (k + 1) := fun k => (pow_succ' σ k).symm
  simp_rw [h1]
  rw [Finset.sum_range_succ, hσ, Finset.sum_range_succ' (fun k => σ ^ k)] <;>
    simp only [pow_zero]

theorem mul_avg (σ : Module.End R M) (p : ℕ) (u : R) (hp : 0 < p) (hσ : σ ^ p = 1) :
    σ * avg σ p u = avg σ p u := by
  show σ * (u • ∑ k ∈ Finset.range p, σ ^ k) = u • ∑ k ∈ Finset.range p, σ ^ k
  rw [mul_smul_comm, sum_shift σ p hp hσ]

theorem pow_mul_avg (σ : Module.End R M) (p : ℕ) (u : R) (hp : 0 < p) (hσ : σ ^ p = 1)
    (k : ℕ) : σ ^ k * avg σ p u = avg σ p u := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih => rw [pow_succ, mul_assoc, mul_avg σ p u hp hσ, ih]

theorem avg_mul_eq (σ : Module.End R M) (p : ℕ) (u : R) (T : Module.End R M) :
    avg σ p u * T = u • ((∑ k ∈ Finset.range p, σ ^ k) * T) := by
  show (u • ∑ k ∈ Finset.range p, σ ^ k) * T = _
  exact smul_mul_assoc _ _ _

-- Scope: B is idempotent.
theorem avg_idem (σ : Module.End R M) (p : ℕ) (u : R) (hp : 0 < p) (hσ : σ ^ p = 1)
    (hu : u * (p : R) = 1) : avg σ p u * avg σ p u = avg σ p u := by
  rw [avg_mul_eq, Finset.sum_mul,
    Finset.sum_congr rfl (fun k _ => pow_mul_avg σ p u hp hσ k),
    Finset.sum_const, Finset.card_range]
  exact smul_nsmul_cancel p u hu _

theorem avg_fixed (σ : Module.End R M) (p : ℕ) (u : R) (hp : 0 < p) (hσ : σ ^ p = 1)
    (x : M) : σ (avg σ p u x) = avg σ p u x :=
  LinearMap.congr_fun (mul_avg σ p u hp hσ) x

theorem fix_pow (σ : Module.End R M) {x : M} (h : σ x = x) (k : ℕ) : (σ ^ k) x = x := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ']
    show σ ((σ ^ k) x) = x
    rw [ih, h]

theorem avg_of_fixed (σ : Module.End R M) (p : ℕ) (u : R) (hu : u * (p : R) = 1)
    {x : M} (h : σ x = x) : avg σ p u x = x := by
  rw [avg_apply, Finset.sum_congr rfl (fun k _ => fix_pow σ h k), Finset.sum_const,
    Finset.card_range]
  exact smul_nsmul_cancel p u hu x

-- Scope: the image of B is exactly the fixed space ker (σ - 1).
theorem range_avg (σ : Module.End R M) (p : ℕ) (u : R) (hp : 0 < p) (hσ : σ ^ p = 1)
    (hu : u * (p : R) = 1) : LinearMap.range (avg σ p u) = LinearMap.ker (σ - 1) := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  show (∃ x, avg σ p u x = y) ↔ σ y - y = 0
  rw [sub_eq_zero]
  constructor
  · rintro ⟨x, rfl⟩
    exact avg_fixed σ p u hp hσ x
  · intro h
    exact ⟨y, avg_of_fixed σ p u hu h⟩

-- Scope: 1 - B kills exactly the σ-fixed vectors.
theorem one_sub_avg_eq_zero_iff (σ : Module.End R M) (p : ℕ) (u : R) (hp : 0 < p)
    (hσ : σ ^ p = 1) (hu : u * (p : R) = 1) (x : M) :
    (1 - avg σ p u) x = 0 ↔ σ x = x := by
  show x - avg σ p u x = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    rw [h]
    exact avg_fixed σ p u hp hσ x
  · intro h
    exact (avg_of_fixed σ p u hu h).symm

theorem iso_pow (σ : Module.End R M) (β : LinearMap.BilinForm R M)
    (hβ : ∀ x y, β (σ x) (σ y) = β x y) (k : ℕ) (x y : M) :
    β ((σ ^ k) x) ((σ ^ k) y) = β x y := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ']
    show β (σ ((σ ^ k) x)) (σ ((σ ^ k) y)) = _
    rw [hβ, ih]

theorem right_avg (σ : Module.End R M) (p : ℕ) (u : R) (hu : u * (p : R) = 1)
    (β : LinearMap.BilinForm R M) (hβ : ∀ x y, β (σ x) (σ y) = β x y)
    (z : M) (hz : σ z = z) (y : M) : β z (avg σ p u y) = β z y := by
  rw [avg_apply, map_smul, map_sum, smul_eq_mul]
  have hk : ∀ k ∈ Finset.range p, β z ((σ ^ k) y) = β z y := by
    intro k _
    have h := iso_pow σ β hβ k z y
    rwa [fix_pow σ hz k] at h
  rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, hu, one_mul]

theorem left_avg (σ : Module.End R M) (p : ℕ) (u : R) (hu : u * (p : R) = 1)
    (β : LinearMap.BilinForm R M) (hβ : ∀ x y, β (σ x) (σ y) = β x y)
    (w : M) (hw : σ w = w) (x : M) : β (avg σ p u x) w = β x w := by
  rw [avg_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, smul_eq_mul]
  have hk : ∀ k ∈ Finset.range p, β ((σ ^ k) x) w = β x w := by
    intro k _
    have h := iso_pow σ β hβ k x w
    rwa [fix_pow σ hw k] at h
  rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, hu, one_mul]

-- Scope: B is self-adjoint for any bilinear form for which σ is an isometry
-- (symmetry of β is not even needed, so this covers the symmetric case).
theorem avg_selfAdjoint (σ : Module.End R M) (p : ℕ) (u : R) (hp : 0 < p)
    (hσ : σ ^ p = 1) (hu : u * (p : R) = 1)
    (β : LinearMap.BilinForm R M) (hβ : ∀ x y, β (σ x) (σ y) = β x y) (x y : M) :
    β (avg σ p u x) y = β x (avg σ p u y) := by
  calc β (avg σ p u x) y = β (avg σ p u x) (avg σ p u y) :=
        (right_avg σ p u hu β hβ _ (avg_fixed σ p u hp hσ x) y).symm
    _ = β x (avg σ p u y) := left_avg σ p u hu β hβ _ (avg_fixed σ p u hp hσ y) x

-- Scope: integrality. If N is a σ-invariant additive subgroup closed under scalars
-- from a subring S containing u = p⁻¹ (i.e. a σ-stable S-submodule), then B and 1 - B
-- preserve N.
theorem avg_integral (σ : Module.End R M) (p : ℕ) (u : R) (S : Subring R) (hS : u ∈ S)
    (N : AddSubgroup M) (hN : ∀ s ∈ S, ∀ x ∈ N, s • x ∈ N)
    (hσN : ∀ x ∈ N, σ x ∈ N) (x : M) (hx : x ∈ N) :
    avg σ p u x ∈ N ∧ (1 - avg σ p u) x ∈ N := by
  have hpow : ∀ k : ℕ, (σ ^ k) x ∈ N := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact hx
    | succ k ih => rw [pow_succ']; exact hσN _ ih
  have hB : avg σ p u x ∈ N := by
    rw [avg_apply]
    exact hN u hS _ (AddSubgroup.sum_mem N (fun k _ => hpow k))
  refine ⟨hB, ?_⟩
  rw [LinearMap.sub_apply]
  exact N.sub_mem hx hB

end SexticAverage

#print axioms SexticAverage.avg_idem
#print axioms SexticAverage.range_avg
#print axioms SexticAverage.one_sub_avg_eq_zero_iff
#print axioms SexticAverage.avg_selfAdjoint
#print axioms SexticAverage.avg_integral
