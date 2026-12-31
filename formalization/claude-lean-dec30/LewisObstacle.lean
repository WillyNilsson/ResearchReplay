import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The finite obstacle step (Lewis, proof of the weak type bound)

On a finite nonempty state space `ι` with a row stochastic matrix `Q`, a stationary
positive measure `π`, parameters `a, δ, lam > 0` (`lam` plays the role of `λ`) and
`f ≥ 0`, we prove:

* existence and uniqueness of `u` with `u i = max 0 (a * (Q u) i + f i - lam) / (a + δ)`;
* for `g = f - ((a + δ) u - a Q u)`: `u ≥ 0`, `0 ≤ g ≤ lam`, `g = lam` where `u > 0`,
  and `∑ π g + δ ∑ π u = ∑ π f`.

Existence uses an elementary Tarski-type argument: the coordinatewise supremum of all
sub-solutions bounded by `M = (∑ f)/δ` is a fixed point. Uniqueness uses the
maximal coordinate difference (contraction factor `a/(a+δ)`).
-/

namespace LewisObstacle

open Finset

/-- The obstacle map `x ↦ max 0 (a Q x + f - lam) / (a + δ)`. -/
noncomputable def T {ι : Type*} [Fintype ι] (Q : ι → ι → ℝ) (f : ι → ℝ) (a δ lam : ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  fun i => max 0 (a * ∑ j, Q i j * x j + f i - lam) / (a + δ)

/-- The good part `g = f - ((a + δ) u - a Q u)`. -/
def gfun {ι : Type*} [Fintype ι] (Q : ι → ι → ℝ) (f : ι → ℝ) (a δ : ℝ) (u : ι → ℝ)
    (i : ι) : ℝ :=
  f i - ((a + δ) * u i - a * ∑ j, Q i j * u j)

/-- Sub-solutions bounded by `M`, evaluated at coordinate `i`. -/
def goodSet {ι : Type*} [Fintype ι] (Q : ι → ι → ℝ) (f : ι → ℝ) (a δ lam M : ℝ)
    (i : ι) : Set ℝ :=
  {t | ∃ x : ι → ℝ, (∀ j, x j ≤ M) ∧ (∀ j, x j ≤ T Q f a δ lam x j) ∧ x i = t}

variable {ι : Type*} [Fintype ι]
variable {Q : ι → ι → ℝ} {f : ι → ℝ} {a δ lam : ℝ}

lemma mem_goodSet {M : ℝ} {i : ι} {t : ℝ} :
    t ∈ goodSet Q f a δ lam M i ↔
      ∃ x : ι → ℝ, (∀ j, x j ≤ M) ∧ (∀ j, x j ≤ T Q f a δ lam x j) ∧ x i = t :=
  Iff.rfl

lemma abs_max0_sub (A B : ℝ) : |max 0 A - max 0 B| ≤ |A - B| := by
  have hA0 : (0:ℝ) ≤ max 0 A := le_max_left 0 A
  have hA1 : A ≤ max 0 A := le_max_right 0 A
  have hB0 : (0:ℝ) ≤ max 0 B := le_max_left 0 B
  have hB1 : B ≤ max 0 B := le_max_right 0 B
  have e1 := le_abs_self (A - B)
  have e2 := neg_abs_le (A - B)
  rw [abs_le]
  rcases max_choice 0 A with h | h <;> rcases max_choice 0 B with h' | h' <;>
    constructor <;> linarith

lemma T_nonneg (ha : 0 < a) (hδ : 0 < δ) (x : ι → ℝ) (i : ι) :
    0 ≤ T Q f a δ lam x i := by
  show 0 ≤ max 0 (a * ∑ j, Q i j * x j + f i - lam) / (a + δ)
  exact div_nonneg (le_max_left _ _) (by linarith)

lemma T_mono (hQ : ∀ i j, 0 ≤ Q i j) (ha : 0 < a) (hδ : 0 < δ) {x y : ι → ℝ}
    (hxy : ∀ j, x j ≤ y j) (i : ι) : T Q f a δ lam x i ≤ T Q f a δ lam y i := by
  show max 0 (a * ∑ j, Q i j * x j + f i - lam) / (a + δ)
      ≤ max 0 (a * ∑ j, Q i j * y j + f i - lam) / (a + δ)
  have hs : ∑ j, Q i j * x j ≤ ∑ j, Q i j * y j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hQ i j)
  have has : a * ∑ j, Q i j * x j ≤ a * ∑ j, Q i j * y j :=
    mul_le_mul_of_nonneg_left hs ha.le
  have hm : max 0 (a * ∑ j, Q i j * x j + f i - lam)
      ≤ max 0 (a * ∑ j, Q i j * y j + f i - lam) :=
    max_le_max (le_refl 0) (by linarith)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (by linarith))

lemma T_bound (hQ : ∀ i j, 0 ≤ Q i j) (hrow : ∀ i, ∑ j, Q i j = 1) (ha : 0 < a)
    (hδ : 0 < δ) (hlam : 0 < lam) {M : ℝ} (hM0 : 0 ≤ M) (hfM : ∀ i, f i ≤ δ * M)
    {x : ι → ℝ} (hxM : ∀ j, x j ≤ M) (i : ι) : T Q f a δ lam x i ≤ M := by
  have hs : ∑ j, Q i j * x j ≤ M :=
    calc ∑ j, Q i j * x j ≤ ∑ j, Q i j * M :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxM j) (hQ i j)
      _ = M := by rw [← Finset.sum_mul, hrow i, one_mul]
  have has : a * ∑ j, Q i j * x j ≤ a * M := mul_le_mul_of_nonneg_left hs ha.le
  have hexp : (a + δ) * M = a * M + δ * M := by ring
  have hm : max 0 (a * ∑ j, Q i j * x j + f i - lam) ≤ (a + δ) * M :=
    max_le (mul_nonneg (by linarith) hM0) (by linarith [hfM i])
  show max 0 (a * ∑ j, Q i j * x j + f i - lam) / (a + δ) ≤ M
  calc max 0 (a * ∑ j, Q i j * x j + f i - lam) / (a + δ) ≤ (a + δ) * M / (a + δ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (by linarith))
    _ = M := mul_div_cancel_left₀ M (add_pos ha hδ).ne'

lemma exists_fixed (hQ : ∀ i j, 0 ≤ Q i j) (hrow : ∀ i, ∑ j, Q i j = 1) (ha : 0 < a)
    (hδ : 0 < δ) (hlam : 0 < lam) (hf : ∀ i, 0 ≤ f i) :
    ∃ u : ι → ℝ, ∀ i, u i = T Q f a δ lam u i := by
  obtain ⟨M, hM0, hfM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, f i ≤ δ * M :=
    ⟨(∑ k, f k) / δ, div_nonneg (Finset.sum_nonneg fun k _ => hf k) hδ.le, fun i => by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hδ.ne']
      exact Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ i)⟩
  have hbdd : ∀ i, BddAbove (goodSet Q f a δ lam M i) := by
    intro i
    refine ⟨M, ?_⟩
    intro t ht
    obtain ⟨x, h2, -, rfl⟩ := mem_goodSet.1 ht
    exact h2 i
  have hne : ∀ i, (goodSet Q f a δ lam M i).Nonempty := fun i =>
    ⟨0, mem_goodSet.2 ⟨0, fun j => hM0, fun j => T_nonneg ha hδ 0 j, rfl⟩⟩
  have hle : ∀ x : ι → ℝ, (∀ j, x j ≤ M) → (∀ j, x j ≤ T Q f a δ lam x j) →
      ∀ i, x i ≤ sSup (goodSet Q f a δ lam M i) :=
    fun x h2 h3 i => le_csSup (hbdd i) (mem_goodSet.2 ⟨x, h2, h3, rfl⟩)
  let u : ι → ℝ := fun i => sSup (goodSet Q f a δ lam M i)
  have huM : ∀ i, u i ≤ M := fun i => csSup_le (hne i) (by
    intro t ht
    obtain ⟨x, h2, -, rfl⟩ := mem_goodSet.1 ht
    exact h2 i)
  have huT : ∀ i, u i ≤ T Q f a δ lam u i := fun i => csSup_le (hne i) (by
    intro t ht
    obtain ⟨x, h2, h3, rfl⟩ := mem_goodSet.1 ht
    exact le_trans (h3 i) (T_mono hQ ha hδ (fun j => hle x h2 h3 j) i))
  have hTu : ∀ i, T Q f a δ lam u i ≤ u i :=
    hle (T Q f a δ lam u) (fun j => T_bound hQ hrow ha hδ hlam hM0 hfM huM j)
      (fun j => T_mono hQ ha hδ huT j)
  exact ⟨u, fun i => le_antisymm (huT i) (hTu i)⟩

lemma fix_mul (hpos : 0 < a + δ) {u : ι → ℝ}
    (hu : ∀ i, u i = max 0 (a * ∑ j, Q i j * u j + f i - lam) / (a + δ)) (i : ι) :
    (a + δ) * u i = max 0 (a * ∑ j, Q i j * u j + f i - lam) := by
  rw [hu i, mul_div_assoc', mul_div_cancel_left₀ _ hpos.ne']

lemma fixed_unique [Nonempty ι] (hQ : ∀ i j, 0 ≤ Q i j) (hrow : ∀ i, ∑ j, Q i j = 1)
    (ha : 0 < a) (hδ : 0 < δ) {u v : ι → ℝ}
    (hu : ∀ i, u i = max 0 (a * ∑ j, Q i j * u j + f i - lam) / (a + δ))
    (hv : ∀ i, v i = max 0 (a * ∑ j, Q i j * v j + f i - lam) / (a + δ)) : u = v := by
  have hpos : 0 < a + δ := add_pos ha hδ
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |u i - v i|) Finset.univ_nonempty
  have hk' : ∀ j, |u j - v j| ≤ |u k - v k| := fun j => hk j (Finset.mem_univ j)
  have hbound : ∀ i, (a + δ) * |u i - v i| ≤ a * |u k - v k| := by
    intro i
    have e1 := fix_mul hpos hu i
    have e2 := fix_mul hpos hv i
    have hdiff : (a * ∑ j, Q i j * u j + f i - lam) - (a * ∑ j, Q i j * v j + f i - lam)
        = a * ∑ j, Q i j * (u j - v j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hsum : |∑ j, Q i j * (u j - v j)| ≤ |u k - v k| :=
      calc |∑ j, Q i j * (u j - v j)| ≤ ∑ j, |Q i j * (u j - v j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, Q i j * |u j - v j| :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hQ i j)]
        _ ≤ ∑ j, Q i j * |u k - v k| :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hk' j) (hQ i j)
        _ = |u k - v k| := by rw [← Finset.sum_mul, hrow i, one_mul]
    calc (a + δ) * |u i - v i| = |(a + δ) * (u i - v i)| := by
          rw [abs_mul, abs_of_pos hpos]
      _ = |max 0 (a * ∑ j, Q i j * u j + f i - lam)
            - max 0 (a * ∑ j, Q i j * v j + f i - lam)| := by
          rw [mul_sub, e1, e2]
      _ ≤ |(a * ∑ j, Q i j * u j + f i - lam) - (a * ∑ j, Q i j * v j + f i - lam)| :=
          abs_max0_sub _ _
      _ = a * |∑ j, Q i j * (u j - v j)| := by rw [hdiff, abs_mul, abs_of_pos ha]
      _ ≤ a * |u k - v k| := mul_le_mul_of_nonneg_left hsum ha.le
  have hk0 : |u k - v k| ≤ 0 := by
    have h := hbound k
    have hexp : (a + δ) * |u k - v k| = a * |u k - v k| + δ * |u k - v k| := by ring
    by_contra hc
    have hc' : 0 < |u k - v k| := not_le.mp hc
    have : 0 < δ * |u k - v k| := mul_pos hδ hc'
    linarith
  funext i
  have h1 : |u i - v i| ≤ 0 := le_trans (hk' i) hk0
  have h0 : u i - v i = 0 := abs_nonpos_iff.mp h1
  linarith

/-- Properties of `g` for any solution `u` of the obstacle equation. -/
theorem obstacle_g (hQ : ∀ i j, 0 ≤ Q i j) (π : ι → ℝ)
    (hstat : ∀ j, ∑ i, π i * Q i j = π j) (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam)
    (hf : ∀ i, 0 ≤ f i) {u : ι → ℝ}
    (hu : ∀ i, u i = max 0 (a * ∑ j, Q i j * u j + f i - lam) / (a + δ)) :
    (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ gfun Q f a δ u i ∧ gfun Q f a δ u i ≤ lam) ∧
      (∀ i, 0 < u i → gfun Q f a δ u i = lam) ∧
      ∑ i, π i * gfun Q f a δ u i + δ * ∑ i, π i * u i = ∑ i, π i * f i := by
  have hpos : 0 < a + δ := add_pos ha hδ
  have hu0 : ∀ i, 0 ≤ u i := fun i => by
    rw [hu i]
    exact div_nonneg (le_max_left _ _) hpos.le
  have hpt : ∀ i, 0 ≤ gfun Q f a δ u i ∧ gfun Q f a δ u i ≤ lam ∧
      (0 < u i → gfun Q f a δ u i = lam) := by
    intro i
    have e := fix_mul hpos hu i
    have hs : 0 ≤ ∑ j, Q i j * u j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hQ i j) (hu0 j)
    have has : 0 ≤ a * ∑ j, Q i j * u j := mul_nonneg ha.le hs
    have m1 := le_max_left 0 (a * ∑ j, Q i j * u j + f i - lam)
    have m2 := le_max_right 0 (a * ∑ j, Q i j * u j + f i - lam)
    have hfi := hf i
    unfold gfun
    rcases max_choice 0 (a * ∑ j, Q i j * u j + f i - lam) with h | h
    · refine ⟨by linarith, by linarith, fun hui => ?_⟩
      have : 0 < (a + δ) * u i := mul_pos hpos hui
      linarith
    · exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  have hswap : ∑ i, π i * ∑ j, Q i j * u j = ∑ j, π j * u j := by
    calc ∑ i, π i * ∑ j, Q i j * u j = ∑ i, ∑ j, π i * Q i j * u j :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, π i * Q i j * u j := Finset.sum_comm
      _ = ∑ j, π j * u j :=
          Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hstat j]
  have hsum : ∑ i, π i * gfun Q f a δ u i = ∑ i, π i * f i - δ * ∑ i, π i * u i
      + a * (∑ i, π i * ∑ j, Q i j * u j - ∑ i, π i * u i) := by
    calc ∑ i, π i * gfun Q f a δ u i
        = ∑ i, (π i * f i - δ * (π i * u i)
            + a * (π i * ∑ j, Q i j * u j - π i * u i)) :=
          Finset.sum_congr rfl fun i _ => by unfold gfun; ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hswap] at hsum
  have hz : a * (∑ j, π j * u j - ∑ i, π i * u i) = 0 := by rw [sub_self, mul_zero]
  exact ⟨hu0, fun i => ⟨(hpt i).1, (hpt i).2.1⟩, fun i => (hpt i).2.2, by linarith⟩

/-- Scope: full finite obstacle step. For a nonempty finite state space, `Q ≥ 0` row
stochastic, `π > 0` stationary for `Q`, `a, δ, lam > 0`, `f ≥ 0`: the obstacle equation
`u i = max 0 (a (Q u) i + f i - lam)/(a+δ)` has a unique solution, and every solution
satisfies `u ≥ 0`, `0 ≤ g ≤ lam`, `g = lam` on `{u > 0}`, `∑ π g + δ ∑ π u = ∑ π f`,
where `g = f - ((a+δ) u - a Q u)`. No extra hypotheses. -/
theorem obstacle_step [Nonempty ι] (hQ : ∀ i j, 0 ≤ Q i j) (hrow : ∀ i, ∑ j, Q i j = 1)
    (π : ι → ℝ) (_hπ : ∀ i, 0 < π i) (hstat : ∀ j, ∑ i, π i * Q i j = π j)
    (ha : 0 < a) (hδ : 0 < δ) (hlam : 0 < lam) (hf : ∀ i, 0 ≤ f i) :
    (∃! u : ι → ℝ, ∀ i, u i = max 0 (a * ∑ j, Q i j * u j + f i - lam) / (a + δ)) ∧
    ∀ u : ι → ℝ, (∀ i, u i = max 0 (a * ∑ j, Q i j * u j + f i - lam) / (a + δ)) →
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ gfun Q f a δ u i ∧ gfun Q f a δ u i ≤ lam) ∧
      (∀ i, 0 < u i → gfun Q f a δ u i = lam) ∧
      ∑ i, π i * gfun Q f a δ u i + δ * ∑ i, π i * u i = ∑ i, π i * f i := by
  refine ⟨?_, fun u hu => obstacle_g hQ π hstat ha hδ hlam hf hu⟩
  obtain ⟨u, hu⟩ := exists_fixed hQ hrow ha hδ hlam hf
  have hu' : ∀ i, u i = max 0 (a * ∑ j, Q i j * u j + f i - lam) / (a + δ) := hu
  exact ⟨u, hu', fun v hv => fixed_unique hQ hrow ha hδ hv hu'⟩

end LewisObstacle

#print axioms LewisObstacle.obstacle_step
#print axioms LewisObstacle.obstacle_g
