import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Exact finite unbiased splitting lemma (decoder decomposition step).

Given a finite type `I`, masses `m i ≥ 0` with `∑ m i = 1` and biases `b i`
with `∑ m i * b i = 0`, we decompose `m` as a convex combination, indexed by
`I × I`, of probability vectors each supported on at most two points and each
unbiased.  Positive masses `m i b i` are matched against negative masses
`-m j b j` with weights proportional to `(m_i b_i)(-m_j b_j)/P`; zero-bias
points get diagonal singletons; the case `P = 0` is handled.
The hypothesis `|b i| ≤ 1` from the manuscript is not needed.
-/

namespace QBiasDecomposition

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- mass at points of positive bias -/
noncomputable def posW (m b : I → ℝ) (i : I) : ℝ := if 0 < b i then m i else 0

/-- mass at points of negative bias -/
noncomputable def negW (m b : I → ℝ) (i : I) : ℝ := if b i < 0 then m i else 0

/-- total positive biased mass `P = ∑ positive m_i b_i` -/
noncomputable def posTot (m b : I → ℝ) : ℝ := ∑ i, posW m b i * b i

/-- the explicit unnormalized component vectors indexed by `I × I` -/
noncomputable def splitVec (m b : I → ℝ) (k : I × I) (x : I) : ℝ :=
  (if x = k.1 then posW m b k.1 else 0) * (negW m b k.2 * -b k.2 / posTot m b)
  + (if x = k.2 then negW m b k.2 else 0) * (posW m b k.1 * b k.1 / posTot m b)
  + (if x = k.1 then (if k.2 = k.1 then m k.1 - posW m b k.1 - negW m b k.1 else 0)
      else 0)

lemma sum_div' (s : Finset I) (f : I → ℝ) (c : ℝ) :
    ∑ i ∈ s, f i / c = (∑ i ∈ s, f i) / c := by
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]

lemma sum_ite_eq_left (a : I) (f : I → ℝ) :
    ∑ i, (if a = i then f i else 0) = f a := by simp

lemma sum_ite_mul_right (a : I) (c : ℝ) (f : I → ℝ) :
    ∑ x, (if x = a then c * f x else 0) = c * f a := by simp

lemma splitVec_apply (m b : I → ℝ) (i j x : I) :
    splitVec m b (i, j) x =
      (if x = i then posW m b i else 0) * (negW m b j * -b j / posTot m b)
      + (if x = j then negW m b j else 0) * (posW m b i * b i / posTot m b)
      + (if x = i then (if j = i then m i - posW m b i - negW m b i else 0) else 0) :=
  rfl

lemma posW_nonneg (m b : I → ℝ) (hm : ∀ i, 0 ≤ m i) (i : I) : 0 ≤ posW m b i := by
  unfold posW
  split_ifs
  · exact hm i
  · exact le_refl 0

lemma negW_nonneg (m b : I → ℝ) (hm : ∀ i, 0 ≤ m i) (i : I) : 0 ≤ negW m b i := by
  unfold negW
  split_ifs
  · exact hm i
  · exact le_refl 0

lemma posW_mul_nonneg (m b : I → ℝ) (hm : ∀ i, 0 ≤ m i) (i : I) :
    0 ≤ posW m b i * b i := by
  unfold posW
  split_ifs with h
  · exact mul_nonneg (hm i) h.le
  · simp

lemma negW_mul_nonneg (m b : I → ℝ) (hm : ∀ i, 0 ≤ m i) (i : I) :
    0 ≤ negW m b i * -b i := by
  unfold negW
  split_ifs with h
  · exact mul_nonneg (hm i) (by linarith)
  · simp

lemma rest_nonneg (m b : I → ℝ) (hm : ∀ i, 0 ≤ m i) (i : I) :
    0 ≤ m i - posW m b i - negW m b i := by
  unfold posW negW
  split_ifs <;> linarith [hm i]

lemma rest_mul_b (m b : I → ℝ) (i : I) :
    (m i - posW m b i - negW m b i) * b i = 0 := by
  rcases lt_trichotomy (b i) 0 with h | h | h
  · have h' : ¬ (0 < b i) := not_lt.mpr h.le
    simp only [posW, negW, if_pos h, if_neg h']
    ring
  · rw [h]; ring
  · have h' : ¬ (b i < 0) := not_lt.mpr h.le
    simp only [posW, negW, if_pos h, if_neg h']
    ring

lemma negTot_eq (m b : I → ℝ) (hb : ∑ i, m i * b i = 0) :
    ∑ j, negW m b j * -b j = posTot m b := by
  have h1 : ∑ i, m i * b i = ∑ i, posW m b i * b i - ∑ i, negW m b i * -b i
      + ∑ i, (m i - posW m b i - negW m b i) * b i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : ∑ i, (m i - posW m b i - negW m b i) * b i = 0 :=
    Finset.sum_eq_zero (fun i _ => rest_mul_b m b i)
  unfold posTot
  linarith

lemma posW_zero (m b : I → ℝ) (hm : ∀ i, 0 ≤ m i) (hP : posTot m b = 0) (i : I) :
    posW m b i = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => posW_mul_nonneg m b hm j)).mp hP i (Finset.mem_univ i)
  by_cases hbi : 0 < b i
  · simp only [posW, if_pos hbi] at h ⊢
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · linarith
  · simp only [posW, if_neg hbi]

lemma negW_zero (m b : I → ℝ) (hm : ∀ i, 0 ≤ m i) (hb : ∑ i, m i * b i = 0)
    (hP : posTot m b = 0) (i : I) : negW m b i = 0 := by
  have hN : ∑ j, negW m b j * -b j = 0 := by rw [negTot_eq m b hb]; exact hP
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => negW_mul_nonneg m b hm j)).mp hN i (Finset.mem_univ i)
  by_cases hbi : b i < 0
  · simp only [negW, if_pos hbi] at h ⊢
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · linarith
  · simp only [negW, if_neg hbi]

-- Scope: exact unnormalized decomposition. The explicit vectors `splitVec m b k`
-- are nonnegative, sum to `m`, are each unbiased, and are supported in {k.1, k.2}.
theorem unnormalized_split (m b : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hb : ∑ i, m i * b i = 0) :
    (∀ k x, 0 ≤ splitVec m b k x) ∧
    (∀ x, ∑ k, splitVec m b k x = m x) ∧
    (∀ k, ∑ x, splitVec m b k x * b x = 0) ∧
    (∀ k x, splitVec m b k x ≠ 0 → x = k.1 ∨ x = k.2) := by
  have hP : 0 ≤ posTot m b := Finset.sum_nonneg (fun i _ => posW_mul_nonneg m b hm i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ x
    rw [splitVec_apply]
    have t1 : 0 ≤ (if x = i then posW m b i else 0) := by
      split_ifs
      · exact posW_nonneg m b hm i
      · exact le_refl 0
    have t2 : 0 ≤ (if x = j then negW m b j else 0) := by
      split_ifs
      · exact negW_nonneg m b hm j
      · exact le_refl 0
    have t3 : 0 ≤ (if x = i then (if j = i then m i - posW m b i - negW m b i else 0)
        else 0) := by
      split_ifs <;> first | exact rest_nonneg m b hm i | exact le_refl 0
    exact add_nonneg (add_nonneg
      (mul_nonneg t1 (div_nonneg (negW_mul_nonneg m b hm j) hP))
      (mul_nonneg t2 (div_nonneg (posW_mul_nonneg m b hm i) hP))) t3
  · intro x
    have S1 : ∑ i, ∑ j, (if x = i then posW m b i else 0)
          * (negW m b j * -b j / posTot m b)
        = posW m b x * ∑ j, negW m b j * -b j / posTot m b := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, sum_ite_eq_left]
    have S2 : ∑ i, ∑ j, (if x = j then negW m b j else 0)
          * (posW m b i * b i / posTot m b)
        = negW m b x * ∑ i, posW m b i * b i / posTot m b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, sum_ite_eq_left]
    have S3 : ∑ i, ∑ j, (if x = i then
          (if j = i then m i - posW m b i - negW m b i else 0) else 0)
        = m x - posW m b x - negW m b x := by
      have h : ∀ i, ∑ j, (if x = i then
            (if j = i then m i - posW m b i - negW m b i else 0) else 0)
          = if x = i then m i - posW m b i - negW m b i else 0 := by
        intro i
        by_cases hx : x = i
        · subst hx; simp
        · simp [hx]
      rw [Finset.sum_congr rfl (fun i _ => h i), sum_ite_eq_left]
    calc ∑ k, splitVec m b k x = ∑ i, ∑ j, splitVec m b (i, j) x := by
          rw [Fintype.sum_prod_type]
      _ = ∑ i, ∑ j, ((if x = i then posW m b i else 0) * (negW m b j * -b j / posTot m b)
          + (if x = j then negW m b j else 0) * (posW m b i * b i / posTot m b)
          + (if x = i then (if j = i then m i - posW m b i - negW m b i else 0)
              else 0)) := rfl
      _ = ∑ i, ∑ j, (if x = i then posW m b i else 0)
            * (negW m b j * -b j / posTot m b)
          + ∑ i, ∑ j, (if x = j then negW m b j else 0)
            * (posW m b i * b i / posTot m b)
          + ∑ i, ∑ j, (if x = i then
            (if j = i then m i - posW m b i - negW m b i else 0) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = posW m b x * ∑ j, negW m b j * -b j / posTot m b
          + negW m b x * ∑ i, posW m b i * b i / posTot m b
          + (m x - posW m b x - negW m b x) := by rw [S1, S2, S3]
      _ = m x := by
          rw [sum_div', sum_div', negTot_eq m b hb]
          change posW m b x * (posTot m b / posTot m b)
            + negW m b x * (posTot m b / posTot m b) + _ = m x
          by_cases h0 : posTot m b = 0
          · rw [posW_zero m b hm h0 x, negW_zero m b hm hb h0 x]; ring
          · rw [div_self h0]; ring
  · rintro ⟨i, j⟩
    have hpt : ∀ x, splitVec m b (i, j) x * b x =
        (if x = i then (posW m b i * (negW m b j * -b j / posTot m b)) * b x else 0)
        + (if x = j then (negW m b j * (posW m b i * b i / posTot m b)) * b x else 0)
        + (if x = i then
            (if j = i then m i - posW m b i - negW m b i else 0) * b x else 0) := by
      intro x
      rw [splitVec_apply]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib,
      Finset.sum_add_distrib, sum_ite_mul_right, sum_ite_mul_right, sum_ite_mul_right]
    by_cases hij : j = i
    · rw [if_pos hij]
      linear_combination rest_mul_b m b i
    · rw [if_neg hij]
      ring
  · rintro ⟨i, j⟩ x hne
    by_contra h
    have h1 : x ≠ i := fun e => h (Or.inl e)
    have h2 : x ≠ j := fun e => h (Or.inr e)
    apply hne
    simp [splitVec_apply, h1, h2]

/-- Normalization of any exact unnormalized decomposition by row sums. -/
theorem normalize_split (m b : I → ℝ) (hsum : ∑ i, m i = 1)
    (u : I × I → I → ℝ) (hu0 : ∀ k x, 0 ≤ u k x) (hum : ∀ x, ∑ k, u k x = m x)
    (hub : ∀ k, ∑ x, u k x * b x = 0) (hus : ∀ k x, u k x ≠ 0 → x = k.1 ∨ x = k.2) :
    ∃ (w : I × I → ℝ) (n : I × I → I → ℝ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ k i, 0 ≤ n k i) ∧
      (∀ k, w k ≠ 0 → ∑ i, n k i = 1) ∧
      (∀ k, ∑ i, n k i * b i = 0) ∧
      (∀ k i, n k i ≠ 0 → i = k.1 ∨ i = k.2) ∧
      (∀ k, (Finset.univ.filter (fun i => n k i ≠ 0)).card ≤ 2) ∧
      (∀ i, ∑ k, w k * n k i = m i) ∧
      (∀ f : I → ℝ, ∑ k, w k * ∑ i, n k i * f i = ∑ i, m i * f i) := by
  obtain ⟨w, hw⟩ : ∃ w : I × I → ℝ, ∀ k, w k = ∑ i, u k i :=
    ⟨fun k => ∑ i, u k i, fun k => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : I × I → I → ℝ, ∀ k i, n k i = u k i / w k :=
    ⟨fun k i => u k i / w k, fun k i => rfl⟩
  have hw0 : ∀ k, 0 ≤ w k := fun k => by
    rw [hw k]; exact Finset.sum_nonneg (fun i _ => hu0 k i)
  have hwn : ∀ k i, w k * n k i = u k i := by
    intro k i
    rw [hn k i]
    by_cases h : w k = 0
    · have h' : u k i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hu0 k j)).mp (by rw [← hw k]; exact h) i (Finset.mem_univ i)
      rw [h, h']; simp
    · calc w k * (u k i / w k) = u k i * (w k / w k) := by ring
        _ = u k i := by rw [div_self h, mul_one]
  have hns : ∀ k i, n k i ≠ 0 → i = k.1 ∨ i = k.2 := by
    intro k i h
    apply hus k i
    intro h0
    apply h
    rw [hn k i, h0, zero_div]
  refine ⟨w, n, hw0, ?_, ?_, ?_, ?_, hns, ?_, ?_, ?_⟩
  · calc ∑ k, w k = ∑ k, ∑ i, u k i := Finset.sum_congr rfl (fun k _ => hw k)
      _ = ∑ i, ∑ k, u k i := Finset.sum_comm
      _ = ∑ i, m i := Finset.sum_congr rfl (fun i _ => hum i)
      _ = 1 := hsum
  · intro k i
    rw [hn k i]
    exact div_nonneg (hu0 k i) (hw0 k)
  · intro k hk
    rw [Finset.sum_congr rfl (fun i _ => hn k i), sum_div', ← hw k]
    exact div_self hk
  · intro k
    have h : ∀ i, n k i * b i = u k i * b i / w k := by
      intro i; rw [hn k i]; ring
    rw [Finset.sum_congr rfl (fun i _ => h i), sum_div', hub k, zero_div]
  · intro k
    have hsub : Finset.univ.filter (fun i => n k i ≠ 0) ⊆ {k.1, k.2} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hns k i hi.2 with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    calc _ ≤ ({k.1, k.2} : Finset I).card := Finset.card_le_card hsub
      _ ≤ ({k.2} : Finset I).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  · intro i
    rw [Finset.sum_congr rfl (fun k _ => hwn k i)]
    exact hum i
  · intro f
    calc ∑ k, w k * ∑ i, n k i * f i = ∑ k, ∑ i, u k i * f i := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [← mul_assoc, hwn k i]
      _ = ∑ i, ∑ k, u k i * f i := Finset.sum_comm
      _ = ∑ i, m i * f i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_mul, hum i]

-- Scope: main splitting lemma. For finite I, m ≥ 0 with ∑ m = 1 and ∑ m_i b_i = 0,
-- m is a convex combination (weights w, index I × I) of vectors n k which are
-- probability vectors whenever w k ≠ 0, all unbiased, all supported on {k.1, k.2}
-- (support size ≤ 2), with mean m and preservation of every linear payoff.
theorem unbiased_split (m b : I → ℝ) (hm : ∀ i, 0 ≤ m i) (hsum : ∑ i, m i = 1)
    (hb : ∑ i, m i * b i = 0) :
    ∃ (w : I × I → ℝ) (n : I × I → I → ℝ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ k i, 0 ≤ n k i) ∧
      (∀ k, w k ≠ 0 → ∑ i, n k i = 1) ∧
      (∀ k, ∑ i, n k i * b i = 0) ∧
      (∀ k i, n k i ≠ 0 → i = k.1 ∨ i = k.2) ∧
      (∀ k, (Finset.univ.filter (fun i => n k i ≠ 0)).card ≤ 2) ∧
      (∀ i, ∑ k, w k * n k i = m i) ∧
      (∀ f : I → ℝ, ∑ k, w k * ∑ i, n k i * f i = ∑ i, m i * f i) := by
  obtain ⟨hu0, hum, hub, hus⟩ := unnormalized_split m b hm hb
  exact normalize_split m b hsum (splitVec m b) hu0 hum hub hus

end QBiasDecomposition

#print axioms QBiasDecomposition.unnormalized_split
#print axioms QBiasDecomposition.unbiased_split
