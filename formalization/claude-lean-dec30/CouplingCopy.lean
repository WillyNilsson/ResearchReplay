import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CouplingCopy

Finite rational duplication of a coupling `π` with positive marginals `p, q`.
Row `i` is duplicated `r i = n * p i` times and column `j` is duplicated
`s j = n * q j` times (sigma types). The expanded matrix is
`P ⟨i,k⟩ ⟨j,l⟩ = n * π i j / (r i * s j)`.
We prove that `P` has all row and column sums equal to one, and that the centered
bilinear mixing inequality with constant `κ` for `π` (weighted by `p`, `q`) is
equivalent to the unweighted one for `P - 1/n` on the expanded index sets.
-/

namespace CouplingCopy

/-- The duplicated matrix `P`. -/
noncomputable def expand {ι J : Type*} (n : ℕ) (r : ι → ℕ) (s : J → ℕ) (π : ι → J → ℝ)
    (u : Σ i, Fin (r i)) (v : Σ j, Fin (s j)) : ℝ :=
  (n : ℝ) * π u.1 v.1 / ((r u.1 : ℝ) * (s v.1 : ℝ))

theorem expand_mk {ι J : Type*} (n : ℕ) (r : ι → ℕ) (s : J → ℕ) (π : ι → J → ℝ)
    (i : ι) (k : Fin (r i)) (j : J) (l : Fin (s j)) :
    expand n r s π ⟨i, k⟩ ⟨j, l⟩ = (n : ℝ) * π i j / ((r i : ℝ) * (s j : ℝ)) := rfl

/-- Block averages of a vector on the expanded index set. -/
noncomputable def avg {β : Type*} (m : β → ℕ) (x : (Σ i, Fin (m i)) → ℝ) (i : β) : ℝ :=
  (∑ k, x ⟨i, k⟩) / (m i : ℝ)

/-- Finite Cauchy–Schwarz against the constant vector. -/
theorem block_cs {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ k, f k) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ k, f k ^ 2 := by
  have h0 : 0 ≤ ∑ k, ∑ l, (f k - f l) ^ 2 :=
    Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg _))
  have h1 : ∑ k, ∑ l, (f k - f l) ^ 2
      = ∑ k, ((Fintype.card α : ℝ) * f k ^ 2 + ∑ l, f l ^ 2 - 2 * f k * ∑ l, f l) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have e : ∀ l, (f k - f l) ^ 2 = f k ^ 2 + f l ^ 2 - 2 * f k * f l := fun l => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ k, ((Fintype.card α : ℝ) * f k ^ 2 + ∑ l, f l ^ 2 - 2 * f k * ∑ l, f l)
      = 2 * ((Fintype.card α : ℝ) * ∑ k, f k ^ 2) - 2 * (∑ k, f k) ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

theorem triple {α β : Type*} [Fintype α] [Fintype β] (c : ℝ) (f : α → ℝ) (g : β → ℝ) :
    c * (∑ k, f k) * (∑ l, g l) = ∑ k, ∑ l, c * f k * g l := by
  have h1 : (∑ k, f k) * (∑ l, g l) = ∑ k, f k * ∑ l, g l := by rw [Finset.sum_mul]
  have h2 : ∀ k, f k * ∑ l, g l = ∑ l, f k * g l := fun k => by rw [Finset.mul_sum]
  rw [mul_assoc, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [h2 k, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

/-- Block averaging contracts: `n * ∑ w a² ≤ ∑ x²` where `a` is the block average. -/
theorem block_bound {β : Type*} [Fintype β] (n : ℕ) (m : β → ℕ) (w : β → ℝ)
    (hm : ∀ i, 0 < m i) (hmw : ∀ i, (m i : ℝ) = n * w i)
    (x : (Σ i, Fin (m i)) → ℝ) :
    (n : ℝ) * ∑ i, w i * avg m x i ^ 2 ≤ ∑ u, x u ^ 2 := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hpos : (0 : ℝ) < m i := by exact_mod_cast hm i
  have hne : (m i : ℝ) ≠ 0 := hpos.ne'
  have hcs : (∑ k, x ⟨i, k⟩) ^ 2 ≤ (m i : ℝ) * ∑ k, x ⟨i, k⟩ ^ 2 := by
    have h := block_cs (fun k : Fin (m i) => x ⟨i, k⟩)
    simp only [Fintype.card_fin] at h
    exact h
  have hX : (∑ k, x ⟨i, k⟩) = (m i : ℝ) * avg m x i := by
    unfold avg
    rw [mul_comm]
    exact (div_eq_iff hne).mp rfl
  rw [hX] at hcs
  have e : (n : ℝ) * (w i * avg m x i ^ 2) = (m i : ℝ) * avg m x i ^ 2 := by
    rw [hmw i]; ring
  rw [e]
  refine le_of_mul_le_mul_left ?_ hpos
  calc (m i : ℝ) * ((m i : ℝ) * avg m x i ^ 2) = ((m i : ℝ) * avg m x i) ^ 2 := by ring
    _ ≤ (m i : ℝ) * ∑ k, x ⟨i, k⟩ ^ 2 := hcs

theorem avg_const {β : Type*} (m : β → ℕ) (hm : ∀ i, 0 < m i) (a : β → ℝ) (i : β) :
    avg m (fun u => a u.1) i = a i := by
  have hne : (m i : ℝ) ≠ 0 := by exact_mod_cast (hm i).ne'
  unfold avg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (div_eq_iff hne).mpr (mul_comm _ _)

theorem sumsq_const {β : Type*} [Fintype β] (n : ℕ) (m : β → ℕ) (w : β → ℝ)
    (hmw : ∀ i, (m i : ℝ) = n * w i) (a : β → ℝ) :
    ∑ u : (Σ i, Fin (m i)), a u.1 ^ 2 = (n : ℝ) * ∑ i, w i * a i ^ 2 := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmw i]
  ring

/-- Key identity: the expanded centered form equals `n` times the original centered
form evaluated at block averages. -/
theorem bilin_eq {ι J : Type*} [Fintype ι] [Fintype J]
    (n : ℕ) (r : ι → ℕ) (s : J → ℕ) (π : ι → J → ℝ) (p : ι → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hr : ∀ i, 0 < r i)
    (hrp : ∀ i, (r i : ℝ) = n * p i) (hsq : ∀ j, (s j : ℝ) = n * q j)
    (x : (Σ i, Fin (r i)) → ℝ) (y : (Σ j, Fin (s j)) → ℝ) :
    ∑ u, ∑ v, (expand n r s π u v - 1 / (n : ℝ)) * x u * y v
      = (n : ℝ) * ∑ i, ∑ j, (π i j - p i * q j) * avg r x i * avg s y j := by
  have hc : ∀ i j, (n : ℝ) * π i j / ((r i : ℝ) * (s j : ℝ)) - 1 / (n : ℝ)
      = (π i j - p i * q j) * ((n : ℝ) / ((r i : ℝ) * (s j : ℝ))) := by
    intro i j
    have hn : (n : ℝ) ≠ 0 := by
      intro h
      have h1 : (0 : ℝ) < r i := by exact_mod_cast hr i
      rw [hrp i, h, zero_mul] at h1
      exact lt_irrefl _ h1
    have hpi := (hp i).ne'
    have hqj := (hq j).ne'
    rw [hrp i, hsq j]
    field_simp
  have hterm : ∀ i j, (π i j - p i * q j) * ((n : ℝ) / ((r i : ℝ) * (s j : ℝ)))
        * (∑ k, x ⟨i, k⟩) * (∑ l, y ⟨j, l⟩)
      = (n : ℝ) * ((π i j - p i * q j) * avg r x i * avg s y j) := by
    intro i j
    unfold avg
    simp only [div_eq_mul_inv, mul_inv]
    ring
  simp only [Fintype.sum_sigma, expand_mk, hc]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← hterm i j, triple]

-- Scope: every row of the duplicated matrix `P` sums to one.
theorem expand_row_sum {ι J : Type*} [Fintype ι] [Fintype J]
    (n : ℕ) (r : ι → ℕ) (s : J → ℕ) (π : ι → J → ℝ) (p : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j)
    (hrow : ∀ i, ∑ j, π i j = p i) (hrp : ∀ i, (r i : ℝ) = n * p i)
    (u : Σ i, Fin (r i)) : ∑ v, expand n r s π u v = 1 := by
  obtain ⟨i, k⟩ := u
  rw [Fintype.sum_sigma]
  have hri : (r i : ℝ) ≠ 0 := by exact_mod_cast (hr i).ne'
  have h1 : ∀ j, ∑ l : Fin (s j), expand n r s π ⟨i, k⟩ ⟨j, l⟩ = (n : ℝ) * π i j / r i := by
    intro j
    have hsj : (s j : ℝ) ≠ 0 := by exact_mod_cast (hs j).ne'
    simp only [expand_mk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp <;> ring
  have h2 : ∀ j, (n : ℝ) * π i j / r i = ((n : ℝ) / r i) * π i j := fun j => by ring
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_congr rfl (fun j _ => h2 j),
    ← Finset.mul_sum, hrow, div_mul_eq_mul_div, ← hrp i]
  exact div_self hri

-- Scope: every column of the duplicated matrix `P` sums to one.
theorem expand_col_sum {ι J : Type*} [Fintype ι] [Fintype J]
    (n : ℕ) (r : ι → ℕ) (s : J → ℕ) (π : ι → J → ℝ) (q : J → ℝ)
    (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j)
    (hcol : ∀ j, ∑ i, π i j = q j) (hsq : ∀ j, (s j : ℝ) = n * q j)
    (v : Σ j, Fin (s j)) : ∑ u, expand n r s π u v = 1 := by
  obtain ⟨j, l⟩ := v
  rw [Fintype.sum_sigma]
  have hsj : (s j : ℝ) ≠ 0 := by exact_mod_cast (hs j).ne'
  have h1 : ∀ i, ∑ k : Fin (r i), expand n r s π ⟨i, k⟩ ⟨j, l⟩ = (n : ℝ) * π i j / s j := by
    intro i
    have hri : (r i : ℝ) ≠ 0 := by exact_mod_cast (hr i).ne'
    simp only [expand_mk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp <;> ring
  have h2 : ∀ i, (n : ℝ) * π i j / s j = ((n : ℝ) / s j) * π i j := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl (fun i _ => h2 i),
    ← Finset.mul_sum, hcol, div_mul_eq_mul_div, ← hsq j]
  exact div_self hsj

-- Scope: the weighted centered mixing inequality for `π` with constant `κ` holds for all
-- `a, b` iff the unweighted centered inequality for `P - 1/n` holds for all vectors on the
-- expanded (sigma-type) index sets. (Norm preservation in finite coordinates.)
theorem mixing_iff {ι J : Type*} [Fintype ι] [Fintype J] [Nonempty ι] [Nonempty J]
    (n : ℕ) (r : ι → ℕ) (s : J → ℕ) (π : ι → J → ℝ) (p : ι → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (_hπ : ∀ i j, 0 ≤ π i j) (_hrow : ∀ i, ∑ j, π i j = p i)
    (_hcol : ∀ j, ∑ i, π i j = q j)
    (_htot : ∑ i, ∑ j, π i j = 1)
    (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j)
    (hrp : ∀ i, (r i : ℝ) = n * p i) (hsq : ∀ j, (s j : ℝ) = n * q j) (κ : ℝ) :
    (∀ a : ι → ℝ, ∀ b : J → ℝ,
      |∑ i, ∑ j, (π i j - p i * q j) * a i * b j| ^ 2
        ≤ κ ^ 2 * (∑ i, p i * a i ^ 2) * (∑ j, q j * b j ^ 2)) ↔
    (∀ x : (Σ i, Fin (r i)) → ℝ, ∀ y : (Σ j, Fin (s j)) → ℝ,
      |∑ u, ∑ v, (expand n r s π u v - 1 / (n : ℝ)) * x u * y v| ^ 2
        ≤ κ ^ 2 * (∑ u, x u ^ 2) * (∑ v, y v ^ 2)) := by
  have hnpos : (0 : ℝ) < n := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have h1 : (0 : ℝ) < r i0 := by exact_mod_cast hr i0
    rw [hrp i0] at h1
    by_contra hcon
    have hle : (n : ℝ) ≤ 0 := not_lt.mp hcon
    have h0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
    rw [h0, zero_mul] at h1
    exact lt_irrefl _ h1
  have hG := bilin_eq n r s π p q hp hq hr hrp hsq
  constructor
  · intro hA x y
    have hPA := block_bound n r p hr hrp x
    have hQB := block_bound n s q hs hsq y
    have hQBnn : 0 ≤ (n : ℝ) * ∑ j, q j * avg s y j ^ 2 :=
      mul_nonneg hnpos.le (Finset.sum_nonneg (fun j _ => mul_nonneg (hq j).le (sq_nonneg _)))
    have hPAnn : 0 ≤ (n : ℝ) * ∑ i, p i * avg r x i ^ 2 :=
      mul_nonneg hnpos.le (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).le (sq_nonneg _)))
    have hSX : 0 ≤ ∑ u, x u ^ 2 := le_trans hPAnn hPA
    have hAxy := hA (avg r x) (avg s y)
    rw [sq_abs] at hAxy
    rw [hG x y, sq_abs]
    calc ((n : ℝ) * ∑ i, ∑ j, (π i j - p i * q j) * avg r x i * avg s y j) ^ 2
        = (n : ℝ) ^ 2 * (∑ i, ∑ j, (π i j - p i * q j) * avg r x i * avg s y j) ^ 2 := by
          ring
      _ ≤ (n : ℝ) ^ 2 * (κ ^ 2 * (∑ i, p i * avg r x i ^ 2) * (∑ j, q j * avg s y j ^ 2)) :=
          mul_le_mul_of_nonneg_left hAxy (sq_nonneg _)
      _ = κ ^ 2 * (((n : ℝ) * ∑ i, p i * avg r x i ^ 2)
            * ((n : ℝ) * ∑ j, q j * avg s y j ^ 2)) := by ring
      _ ≤ κ ^ 2 * ((∑ u, x u ^ 2) * (∑ v, y v ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hPA hQB hQBnn hSX) (sq_nonneg _)
      _ = κ ^ 2 * (∑ u, x u ^ 2) * (∑ v, y v ^ 2) := by ring
  · intro hB a b
    have hx : |∑ u, ∑ v, (expand n r s π u v - 1 / (n : ℝ)) * a u.1 * b v.1| ^ 2
        ≤ κ ^ 2 * (∑ u : (Σ i, Fin (r i)), a u.1 ^ 2)
            * (∑ v : (Σ j, Fin (s j)), b v.1 ^ 2) := hB _ _
    rw [hG (fun u => a u.1) (fun v => b v.1), sq_abs, sumsq_const n r p hrp a,
      sumsq_const n s q hsq b] at hx
    simp only [avg_const r hr a, avg_const s hs b] at hx
    rw [sq_abs]
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hnpos 2
    refine le_of_mul_le_mul_left ?_ hn2
    calc (n : ℝ) ^ 2 * (∑ i, ∑ j, (π i j - p i * q j) * a i * b j) ^ 2
        = ((n : ℝ) * ∑ i, ∑ j, (π i j - p i * q j) * a i * b j) ^ 2 := by ring
      _ ≤ κ ^ 2 * ((n : ℝ) * ∑ i, p i * a i ^ 2) * ((n : ℝ) * ∑ j, q j * b j ^ 2) := hx
      _ = (n : ℝ) ^ 2 * (κ ^ 2 * (∑ i, p i * a i ^ 2) * (∑ j, q j * b j ^ 2)) := by ring

end CouplingCopy

#print axioms CouplingCopy.expand_row_sum
#print axioms CouplingCopy.expand_col_sum
#print axioms CouplingCopy.mixing_iff
