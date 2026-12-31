import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MarkovResolvent

variable {ι : Type*} [Fintype ι]

/-- The tilted killed-walk operator
`L(v) i = (k i + ∑ j q i j + τ i) * v i - ∑ j q i j * z i j * v j`. -/
def Lop (q z : ι → ι → ℝ) (k τ : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := (k i + ∑ j, q i j + τ i) * v i - ∑ j, q i j * z i j * v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hs : ∑ j, q i j * z i j * (c * v j) = c * ∑ j, q i j * z i j * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hs]
    ring

theorem Lop_apply (q z : ι → ι → ℝ) (k τ : ι → ℝ) (v : ι → ℝ) (i : ι) :
    Lop q z k τ v i = (k i + ∑ j, q i j + τ i) * v i - ∑ j, q i j * z i j * v j := rfl

variable [Nonempty ι]

/-- Minimum principle: if `L v ≥ 0` then `v ≥ 0`. -/
theorem nonneg_of_L_nonneg (q z : ι → ι → ℝ) (k τ : ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hk : ∀ i, 0 ≤ k i) (hτ : ∀ i, 0 ≤ τ i)
    (hz0 : ∀ i j, 0 < z i j) (hz1 : ∀ i j, z i j ≤ 1)
    (hacc : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, 0 < q i j → j ∈ S) →
      ∃ i ∈ S, 0 < k i)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ Lop q z k τ v i) : ∀ i, 0 ≤ v i := by
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  by_contra hneg
  obtain ⟨i1, hi1'⟩ := not_forall.mp hneg
  have hi1 : v i1 < 0 := not_le.mp hi1'
  have hm : v i0 < 0 := lt_of_le_of_lt (hmin i1 (Finset.mem_univ _)) hi1
  have key : ∀ i, v i = v i0 → k i = 0 ∧ ∀ j, 0 < q i j → v j = v i0 := by
    intro i hi
    have hL := hv i
    rw [Lop_apply, hi] at hL
    have hsplit : (k i + ∑ j, q i j + τ i) * v i0 - ∑ j, q i j * z i j * v j
        = k i * v i0 + τ i * v i0 + ∑ j, (q i j * v i0 - q i j * z i j * v j) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hsplit] at hL
    have hterm : ∀ j, q i j * v i0 - q i j * z i j * v j ≤ 0 := by
      intro j
      have hzv : v i0 ≤ z i j * v j := by
        rcases le_or_gt 0 (v j) with h | h
        · have := mul_nonneg (le_of_lt (hz0 i j)) h
          linarith
        · have h1 := mul_nonneg (sub_nonneg.mpr (hz1 i j)) (le_of_lt (neg_pos.mpr h))
          have e : (1 - z i j) * -v j = z i j * v j - v j := by ring
          have h2 := hmin j (Finset.mem_univ _)
          linarith
      have h2 : q i j * v i0 ≤ q i j * (z i j * v j) := mul_le_mul_of_nonneg_left hzv (hq i j)
      rw [← mul_assoc] at h2
      linarith
    have hk0 : k i * v i0 ≤ 0 := by nlinarith [hk i]
    have hτ0 : τ i * v i0 ≤ 0 := by nlinarith [hτ i]
    have hsum_le : ∑ j, (q i j * v i0 - q i j * z i j * v j) ≤ 0 :=
      Finset.sum_nonpos (fun j _ => hterm j)
    have hsum0 : ∑ j, (q i j * v i0 - q i j * z i j * v j) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hterm j)).mp hsum0
    constructor
    · by_contra hne
      have hpos : 0 < k i := lt_of_le_of_ne (hk i) (Ne.symm hne)
      have := mul_neg_of_pos_of_neg hpos hm
      linarith
    · intro j hqj
      have hj := hall j (Finset.mem_univ _)
      have e : q i j * (v i0 - z i j * v j) = 0 := by linear_combination hj
      have hzv : v i0 = z i j * v j := by
        rcases mul_eq_zero.mp e with h | h
        · linarith
        · linarith
      have hvj_neg : v j < 0 := by
        by_contra hc
        have hc' : 0 ≤ v j := not_lt.mp hc
        have := mul_nonneg (hz0 i j).le hc'
        linarith
      have e2 : (1 - z i j) * -v j = z i j * v j - v j := by ring
      have h3 := mul_nonneg (sub_nonneg.mpr (hz1 i j)) (neg_nonneg.mpr hvj_neg.le)
      have h4 := hmin j (Finset.mem_univ _)
      linarith
  obtain ⟨i, hiS, hki⟩ := hacc {i | v i = v i0} ⟨i0, show v i0 = v i0 from rfl⟩
    (fun i hi j hqj => (key i hi).2 j hqj)
  have := (key i hiS).1
  linarith

/-- Strict positivity: if `v ≥ 0`, `L v = h ≥ 0` and every closed set sees `h > 0`. -/
theorem pos_of_L_eq (q z : ι → ι → ℝ) (k τ : ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hz0 : ∀ i j, 0 < z i j)
    (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hacch : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, 0 < q i j → j ∈ S) →
      ∃ i ∈ S, 0 < h i)
    (v : ι → ℝ) (hv0 : ∀ i, 0 ≤ v i) (hLv : ∀ i, Lop q z k τ v i = h i) :
    ∀ i, 0 < v i := by
  by_contra hc
  obtain ⟨i1, hi1'⟩ := not_forall.mp hc
  have hi1 : v i1 ≤ 0 := not_lt.mp hi1'
  have hi1z : v i1 = 0 := le_antisymm hi1 (hv0 i1)
  have key : ∀ i, v i = 0 → h i = 0 ∧ ∀ j, 0 < q i j → v j = 0 := by
    intro i hi
    have hL := hLv i
    rw [Lop_apply, hi, mul_zero, zero_sub] at hL
    have hterm : ∀ j ∈ Finset.univ, 0 ≤ q i j * z i j * v j :=
      fun j _ => mul_nonneg (mul_nonneg (hq i j) (hz0 i j).le) (hv0 j)
    have hsum := Finset.sum_nonneg hterm
    have hsum0 : ∑ j, q i j * z i j * v j = 0 := by linarith [hh i]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0
    refine ⟨by linarith, fun j hqj => ?_⟩
    have hj := hall j (Finset.mem_univ _)
    rcases mul_eq_zero.mp hj with h1 | h1
    · exact absurd h1 (ne_of_gt (mul_pos hqj (hz0 i j)))
    · exact h1
  obtain ⟨i, hiS, hhi⟩ := hacch {i | v i = 0} ⟨i1, show v i1 = 0 from hi1z⟩
    (fun i hi j hqj => (key i hi).2 j hqj)
  have := (key i hiS).1
  linarith

/-- Main theorem (scope: finite nonempty state space, rates `q ≥ 0`, killing `k ≥ 0`,
`τ ≥ 0`, `0 < z ≤ 1`, every nonempty forward-closed set for positive `q` contains a
point with `k > 0`). For every `h ≥ 0` there is a unique solution of `L v = h`
(unique among all real vectors), and it is nonnegative; if moreover every nonempty
forward-closed set contains a point with `h > 0`, the solution is strictly positive. -/
theorem tilted_killed_walk_resolvent (q z : ι → ι → ℝ) (k τ : ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hk : ∀ i, 0 ≤ k i) (hτ : ∀ i, 0 ≤ τ i)
    (hz0 : ∀ i j, 0 < z i j) (hz1 : ∀ i j, z i j ≤ 1)
    (hacc : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, 0 < q i j → j ∈ S) →
      ∃ i ∈ S, 0 < k i)
    (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) :
    (∃ v, Lop q z k τ v = h ∧ (∀ i, 0 ≤ v i) ∧ ∀ w, Lop q z k τ w = h → w = v) ∧
    ((∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, 0 < q i j → j ∈ S) →
        ∃ i ∈ S, 0 < h i) →
      ∀ v, Lop q z k τ v = h → ∀ i, 0 < v i) := by
  have hinj : Function.Injective (Lop q z k τ) := by
    intro a b hab
    have hd1 : Lop q z k τ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hd2 : Lop q z k τ (b - a) = 0 := by rw [map_sub, hab, sub_self]
    have n1 := nonneg_of_L_nonneg q z k τ hq hk hτ hz0 hz1 hacc (a - b)
      (fun i => by simp [hd1])
    have n2 := nonneg_of_L_nonneg q z k τ hq hk hτ hz0 hz1 hacc (b - a)
      (fun i => by simp [hd2])
    funext i
    have e1 := n1 i
    have e2 := n2 i
    simp only [Pi.sub_apply] at e1 e2
    linarith
  have hsurj : Function.Surjective (Lop q z k τ) :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨v, hv⟩ := hsurj h
  have hnn : ∀ w, Lop q z k τ w = h → ∀ i, 0 ≤ w i := by
    intro w hw
    exact nonneg_of_L_nonneg q z k τ hq hk hτ hz0 hz1 hacc w
      (fun i => by rw [hw]; exact hh i)
  refine ⟨⟨v, hv, hnn v hv, fun w hw => hinj (hw.trans hv.symm)⟩, ?_⟩
  intro hacch w hw
  exact pos_of_L_eq q z k τ hq hz0 h hh hacch w (hnn w hw) (fun i => by rw [hw])

end MarkovResolvent

#print axioms MarkovResolvent.tilted_killed_walk_resolvent
