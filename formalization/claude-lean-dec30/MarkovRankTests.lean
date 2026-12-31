import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# MarkovRankTests

Deterministic core of the "no simultaneous nonexceptional witnesses" step.

* Labels live in an arbitrary linear order `α`.
* A reference list `R : List α` gives the normalized strict rank
  `rank R x = #{z ∈ R | z < x} / length R`.
* For a site with label `x` and number `l`, put `r = rank R x`, `s = rank S x`,
  `w = l - r`.
* `I` is the open middle half of `(r, l)`, empty if `r ≥ l`.
* The site is exceptional if `|l - s| ≥ w/4`.
* The reflected test swaps the roles of the exterior blocks `R` and `S`.

The probabilistic parts of the manuscript, such as expectations, reflection
invariance and integration in `a`, are not formalized. We prove only the
pointwise deterministic statement and the pointwise product bound for the
clipped tests.
-/

namespace MarkovRankTests

variable {α : Type*} [LinearOrder α]

/-- Normalized strict rank: number of labels of `R` strictly below `x`, divided by length. -/
noncomputable def rank (R : List α) (x : α) : ℝ :=
  (R.countP (fun z => decide (z < x)) : ℝ) / (R.length : ℝ)

theorem countP_lt_mono (R : List α) {x y : α} (h : x ≤ y) :
    R.countP (fun z => decide (z < x)) ≤ R.countP (fun z => decide (z < y)) := by
  induction R with
  | nil => simp
  | cons z t ih =>
    rw [List.countP_cons, List.countP_cons]
    split_ifs with h1 h2 h2
    · omega
    · exfalso
      simp only [decide_eq_true_eq] at h1 h2
      exact h2 (lt_of_lt_of_le h1 h)
    · omega
    · omega

/-- Rank monotonicity on each list. -/
theorem rank_mono (R : List α) {x y : α} (h : x ≤ y) : rank R x ≤ rank R y := by
  unfold rank
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact_mod_cast countP_lt_mono R h

theorem lt_of_rank_lt (R : List α) {x y : α} (h : rank R x < rank R y) : x < y := by
  by_contra hxy
  exact absurd (rank_mono R (not_lt.mp hxy)) (not_le.mpr h)

/-- `a` lies in the open middle half of `(r, l)`, which is empty unless `r < l`. -/
def inMid (r l a : ℝ) : Prop :=
  r < l ∧ r + (l - r) / 4 < a ∧ a < l - (l - r) / 4

/-- Exceptional site: `|l - s| ≥ w/4` with `w = l - r`. -/
def Exceptional (r l s : ℝ) : Prop :=
  (l - r) / 4 ≤ |l - s|

/-- Whenever `a ∈ I` and the site is not exceptional, `r < a < s`. -/
theorem between_of_nonexceptional {r l s a : ℝ} (ha : inMid r l a)
    (hn : ¬ Exceptional r l s) : r < a ∧ a < s := by
  obtain ⟨h1, h2, h3⟩ := ha
  have hn' : |l - s| < (l - r) / 4 := not_le.mp hn
  have h4 := (abs_lt.mp hn').1
  have h5 := (abs_lt.mp hn').2
  constructor <;> linarith

/-- Scope: deterministic impossibility of simultaneous nonexceptional witnesses.
The labels may be tied. The first witness uses blocks `(R, S)`. The second
witness is reflected and uses `(S, R)`. -/
theorem no_simultaneous (R S : List α) (x y : α) (l l' a : ℝ)
    (hx : inMid (rank R x) l a) (hxn : ¬ Exceptional (rank R x) l (rank S x))
    (hy : inMid (rank S y) l' a) (hyn : ¬ Exceptional (rank S y) l' (rank R y)) :
    False := by
  obtain ⟨h1, h2⟩ := between_of_nonexceptional hx hxn
  obtain ⟨h3, h4⟩ := between_of_nonexceptional hy hyn
  have hxy : x < y := lt_of_rank_lt R (by linarith)
  have hyx : y < x := lt_of_rank_lt S (by linarith)
  exact lt_asymm hxy hyx

open Classical in
/-- Weighted finite sum `∑_{i ∈ J} p_i 1[W i]`. -/
noncomputable def wsum {ι : Type*} (J : Finset ι) (p : ι → ℝ) (W : ι → Prop) : ℝ :=
  ∑ i ∈ J, if W i then p i else 0

theorem wsum_nonneg {ι : Type*} (J : Finset ι) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (W : ι → Prop) : 0 ≤ wsum J p W := by
  unfold wsum
  apply Finset.sum_nonneg
  intro i _
  by_cases hw : W i
  · rw [if_pos hw]; exact hp i
  · rw [if_neg hw]

theorem wsum_eq_of_imp {ι : Type*} (J : Finset ι) (p : ι → ℝ) (W X : ι → Prop)
    (h : ∀ i ∈ J, W i → X i) : wsum J p W = wsum J p (fun i => W i ∧ X i) := by
  unfold wsum
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hw : W i
  · rw [if_pos hw, if_pos (show W i ∧ X i from ⟨hw, h i hi hw⟩)]
  · rw [if_neg hw, if_neg (show ¬ (W i ∧ X i) from fun hh => hw hh.1)]

/-- Abstract product bound. If one side has only witnesses satisfying `X`, the
product of the clipped tests is at most the sum of the uncapped restricted tests. -/
theorem prod_bound {ι κ : Type*} (J : Finset ι) (K : Finset κ) (p : ι → ℝ) (q : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (c : ℝ) (hc : 0 ≤ c)
    (W X : ι → Prop) (W' X' : κ → Prop)
    (h : (∀ i ∈ J, W i → X i) ∨ (∀ j ∈ K, W' j → X' j)) :
    min 1 (c * wsum J p W) * min 1 (c * wsum K q W') ≤
      c * wsum J p (fun i => W i ∧ X i) + c * wsum K q (fun j => W' j ∧ X' j) := by
  have hA := wsum_nonneg J p hp W
  have hB := wsum_nonneg K q hq W'
  have hAX := wsum_nonneg J p hp (fun i => W i ∧ X i)
  have hBX := wsum_nonneg K q hq (fun j => W' j ∧ X' j)
  have hT0 : 0 ≤ min 1 (c * wsum J p W) := le_min zero_le_one (mul_nonneg hc hA)
  have hT'0 : 0 ≤ min 1 (c * wsum K q W') := le_min zero_le_one (mul_nonneg hc hB)
  have hT1 : min 1 (c * wsum J p W) ≤ 1 := min_le_left _ _
  have hT'1 : min 1 (c * wsum K q W') ≤ 1 := min_le_left _ _
  have hTc : min 1 (c * wsum J p W) ≤ c * wsum J p W := min_le_right _ _
  have hT'c : min 1 (c * wsum K q W') ≤ c * wsum K q W' := min_le_right _ _
  have h1 := mul_le_of_le_one_right hT0 hT'1
  have h2 := mul_le_of_le_one_left hT'0 hT1
  have hcAX := mul_nonneg hc hAX
  have hcBX := mul_nonneg hc hBX
  rcases h with h | h
  · have heq := wsum_eq_of_imp J p W X h
    have hTc' : min 1 (c * wsum J p W) ≤ c * wsum J p (fun i => W i ∧ X i) := by
      rw [← heq]; exact hTc
    linarith
  · have heq := wsum_eq_of_imp K q W' X' h
    have hT'c' : min 1 (c * wsum K q W') ≤ c * wsum K q (fun j => W' j ∧ X' j) := by
      rw [← heq]; exact hT'c
    linarith

/-- Clipped weighted test `T_m(a) = min{1, (ρ m)⁻¹ ∑_{i ∈ J} p_i 1[a ∈ I_i]}`. -/
noncomputable def clippedTest {ι : Type*} (ρ : ℝ) (m : ℕ) (J : Finset ι) (p : ι → ℝ)
    (R _S : List α) (x : ι → α) (l : ι → ℝ) (a : ℝ) : ℝ :=
  min 1 (1 / (ρ * (m : ℝ)) * wsum J p (fun i => inMid (rank R (x i)) (l i) a))

/-- Uncapped test restricted to exceptional witnesses. -/
noncomputable def excTest {ι : Type*} (ρ : ℝ) (m : ℕ) (J : Finset ι) (p : ι → ℝ)
    (R S : List α) (x : ι → α) (l : ι → ℝ) (a : ℝ) : ℝ :=
  1 / (ρ * (m : ℝ)) * wsum J p (fun i => inMid (rank R (x i)) (l i) a ∧
      Exceptional (rank R (x i)) (l i) (rank S (x i)))

/-- Scope: pointwise product bound for each `a`. The direct test uses `(R, S)`.
The reflected test `T*` uses `(S, R)` and may have its own labels, sites and
weights. The product is bounded by the sum of the two uncapped tests restricted
to exceptional witnesses. Expectation and integration in `a` are not included. -/
theorem product_bound {ι κ : Type*} (R S : List α) (J : Finset ι) (K : Finset κ)
    (p : ι → ℝ) (q : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (x : ι → α) (y : κ → α) (l : ι → ℝ) (l' : κ → ℝ)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (m : ℕ) (a : ℝ) :
    clippedTest ρ m J p R S x l a * clippedTest ρ m K q S R y l' a ≤
      excTest ρ m J p R S x l a + excTest ρ m K q S R y l' a := by
  have hc : 0 ≤ 1 / (ρ * (m : ℝ)) :=
    div_nonneg zero_le_one (mul_nonneg hρ (Nat.cast_nonneg m))
  have hdisj :
      (∀ i ∈ J, inMid (rank R (x i)) (l i) a →
          Exceptional (rank R (x i)) (l i) (rank S (x i))) ∨
      (∀ j ∈ K, inMid (rank S (y j)) (l' j) a →
          Exceptional (rank S (y j)) (l' j) (rank R (y j))) := by
    by_cases h1 : ∀ i ∈ J, inMid (rank R (x i)) (l i) a →
        Exceptional (rank R (x i)) (l i) (rank S (x i))
    · exact Or.inl h1
    · right
      intro j _ hWj
      by_contra hXj
      apply h1
      intro i _ hWi
      by_contra hXi
      exact no_simultaneous R S (x i) (y j) (l i) (l' j) a hWi hXi hWj hXj
  unfold clippedTest excTest
  exact prod_bound J K p q hp hq _ hc
    (fun i => inMid (rank R (x i)) (l i) a)
    (fun i => Exceptional (rank R (x i)) (l i) (rank S (x i)))
    (fun j => inMid (rank S (y j)) (l' j) a)
    (fun j => Exceptional (rank S (y j)) (l' j) (rank R (y j))) hdisj

end MarkovRankTests

#print axioms MarkovRankTests.rank_mono
#print axioms MarkovRankTests.no_simultaneous
#print axioms MarkovRankTests.product_bound
