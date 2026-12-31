import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PxRectangle

Deterministic combinatorial part of the triangular-sum estimate (Nilsson, `px.tex`,
Lemma `pair`):

* `triangle_split`: one level of the nested partition.  A parent interval is
  indexed by `Fin n`, and its children are the fibres of a monotone block index
  `b : Fin n → Fin m`, so the children are ordered consecutive intervals.  The
  triangle sum `∑_{i ≤ j} s_i h_j` equals the sum of the triangles inside the
  children plus the rectangles `∑_{A < B} (∑_{i ∈ A} s_i)(∑_{j ∈ B} h_j)`.
  Several parents are handled by applying this to each parent and adding.
* `rectangle_bound`: for arbitrary finite index sets and any zero-one rectangle
  predicate with row and column degrees at most `D`,
  `|∑_{edges} x_i y_j|² ≤ D² (∑ x_i²)(∑ y_j²)`, by Cauchy–Schwarz and degree counting.
-/

namespace PxRectangle

-- Scope: one parent split into ordered consecutive children given by a monotone
-- block index; triangle = child triangles + ordered rectangles (exact identity).
theorem triangle_split (n m : ℕ) (b : Fin n → Fin m) (hb : Monotone b)
    (s h : Fin n → ℝ) :
    (∑ i, ∑ j, if i ≤ j then s i * h j else 0) =
      (∑ i, ∑ j, if i ≤ j ∧ b i = b j then s i * h j else 0) +
      ∑ A, ∑ B, if A < B then
        (∑ i, if b i = A then s i else 0) * (∑ j, if b j = B then h j else 0) else 0 := by
  have hpt : ∀ i j, (if i ≤ j then s i * h j else 0) =
      (if i ≤ j ∧ b i = b j then s i * h j else 0) +
        (if b i < b j then s i * h j else 0) := by
    intro i j
    by_cases hij : i ≤ j
    · have hle : b i ≤ b j := hb hij
      rcases lt_or_eq_of_le hle with hlt | heq
      · simp [hij, hlt, ne_of_lt hlt]
      · simp [hij, heq]
    · have hji : j < i := not_le.mp hij
      have hle : b j ≤ b i := hb hji.le
      have hn : ¬ b i < b j := not_lt.mpr hle
      simp [hij, hn]
  have key : ∀ A B, (if A < B then
        (∑ i, if b i = A then s i else 0) * (∑ j, if b j = B then h j else 0) else 0) =
      ∑ i, ∑ j, if b i = A ∧ b j = B ∧ A < B then s i * h j else 0 := by
    intro A B
    by_cases hAB : A < B
    · rw [if_pos hAB, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h1 : b i = A <;> by_cases h2 : b j = B <;> simp [h1, h2, hAB]
    · rw [if_neg hAB]
      symm
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      simp [hAB]
  have pt2 : ∀ i j, (∑ A, ∑ B, if b i = A ∧ b j = B ∧ A < B then s i * h j else 0) =
      if b i < b j then s i * h j else 0 := by
    intro i j
    have e1 : (∑ A, ∑ B, if b i = A ∧ b j = B ∧ A < B then s i * h j else 0) =
        ∑ B, if b i = b i ∧ b j = B ∧ b i < B then s i * h j else 0 :=
      Finset.sum_eq_single_of_mem (b i) (Finset.mem_univ _)
        (fun A _ hA => Finset.sum_eq_zero (fun B _ => by simp [Ne.symm hA]))
    have e2 : (∑ B, if b i = b i ∧ b j = B ∧ b i < B then s i * h j else 0) =
        if b i = b i ∧ b j = b j ∧ b i < b j then s i * h j else 0 :=
      Finset.sum_eq_single_of_mem (b j) (Finset.mem_univ _)
        (fun B _ hB => by simp [Ne.symm hB])
    rw [e1, e2]
    simp
  have hR : (∑ A, ∑ B, if A < B then
        (∑ i, if b i = A then s i else 0) * (∑ j, if b j = B then h j else 0) else 0) =
      ∑ i, ∑ j, if b i < b j then s i * h j else 0 := by
    calc (∑ A, ∑ B, if A < B then
          (∑ i, if b i = A then s i else 0) * (∑ j, if b j = B then h j else 0) else 0)
        = ∑ A, ∑ B, ∑ i, ∑ j,
            (if b i = A ∧ b j = B ∧ A < B then s i * h j else 0) :=
          Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => key A B
      _ = ∑ A, ∑ i, ∑ B, ∑ j,
            (if b i = A ∧ b j = B ∧ A < B then s i * h j else 0) := by
          apply Finset.sum_congr rfl
          intro A _
          exact Finset.sum_comm
      _ = ∑ i, ∑ A, ∑ B, ∑ j,
            (if b i = A ∧ b j = B ∧ A < B then s i * h j else 0) := Finset.sum_comm
      _ = ∑ i, ∑ A, ∑ j, ∑ B,
            (if b i = A ∧ b j = B ∧ A < B then s i * h j else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro A _
          exact Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ A, ∑ B,
            (if b i = A ∧ b j = B ∧ A < B then s i * h j else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ i, ∑ j, if b i < b j then s i * h j else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact pt2 i j
  calc (∑ i, ∑ j, if i ≤ j then s i * h j else 0)
      = ∑ i, ∑ j, ((if i ≤ j ∧ b i = b j then s i * h j else 0) +
          (if b i < b j then s i * h j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
    _ = (∑ i, ∑ j, if i ≤ j ∧ b i = b j then s i * h j else 0) +
          ∑ i, ∑ j, if b i < b j then s i * h j else 0 := by
        simp only [Finset.sum_add_distrib]
    _ = _ := by rw [hR]

-- Scope: arbitrary finite index sets, arbitrary real (possibly zero) entries, any
-- zero-one rectangle predicate with row/column degrees ≤ D:
-- (∑_{edges} x_i y_j)² ≤ D² (∑ x_i²)(∑ y_j²).
theorem rectangle_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ) (E : ι → κ → Prop)
    [∀ i j, Decidable (E i j)] (D : ℕ)
    (hrow : ∀ i ∈ I, (J.filter (fun j => E i j)).card ≤ D)
    (hcol : ∀ j ∈ J, (I.filter (fun i => E i j)).card ≤ D)
    (x : ι → ℝ) (y : κ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ J, if E i j then x i * y j else 0) ^ 2 ≤
      (D : ℝ) ^ 2 * (∑ i ∈ I, x i ^ 2) * (∑ j ∈ J, y j ^ 2) := by
  have hsum : ∀ F : ι → κ → ℝ,
      ∑ p ∈ (I ×ˢ J).filter (fun p : ι × κ => E p.1 p.2), F p.1 p.2 =
        ∑ i ∈ I, ∑ j ∈ J, if E i j then F i j else 0 := by
    intro F
    simp only [Finset.sum_filter, Finset.sum_product]
  have h1 : ∑ p ∈ (I ×ˢ J).filter (fun p : ι × κ => E p.1 p.2), x p.1 * y p.2 =
      ∑ i ∈ I, ∑ j ∈ J, if E i j then x i * y j else 0 := hsum (fun i j => x i * y j)
  have h2 : ∑ p ∈ (I ×ˢ J).filter (fun p : ι × κ => E p.1 p.2), x p.1 ^ 2 =
      ∑ i ∈ I, ∑ j ∈ J, if E i j then x i ^ 2 else 0 := hsum (fun i _ => x i ^ 2)
  have h3 : ∑ p ∈ (I ×ˢ J).filter (fun p : ι × κ => E p.1 p.2), y p.2 ^ 2 =
      ∑ i ∈ I, ∑ j ∈ J, if E i j then y j ^ 2 else 0 := hsum (fun _ j => y j ^ 2)
  have hS : (∑ p ∈ (I ×ˢ J).filter (fun p : ι × κ => E p.1 p.2), x p.1 * y p.2) ^ 2 ≤
      (∑ p ∈ (I ×ˢ J).filter (fun p : ι × κ => E p.1 p.2), x p.1 ^ 2) *
        (∑ p ∈ (I ×ˢ J).filter (fun p : ι × κ => E p.1 p.2), y p.2 ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [h1, h2, h3] at hS
  have hx : (∑ i ∈ I, ∑ j ∈ J, if E i j then x i ^ 2 else 0) ≤
      (D : ℝ) * ∑ i ∈ I, x i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have e : (∑ j ∈ J, if E i j then x i ^ 2 else 0) =
        ∑ j ∈ J.filter (fun j => E i j), x i ^ 2 := (Finset.sum_filter _ _).symm
    rw [e, Finset.sum_const, nsmul_eq_mul]
    have hc : ((J.filter (fun j => E i j)).card : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast hrow i hi
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hy : (∑ i ∈ I, ∑ j ∈ J, if E i j then y j ^ 2 else 0) ≤
      (D : ℝ) * ∑ j ∈ J, y j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have e : (∑ i ∈ I, if E i j then y j ^ 2 else 0) =
        ∑ i ∈ I.filter (fun i => E i j), y j ^ 2 := (Finset.sum_filter _ _).symm
    rw [e, Finset.sum_const, nsmul_eq_mul]
    have hc : ((I.filter (fun i => E i j)).card : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast hcol j hj
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hX : 0 ≤ ∑ i ∈ I, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hPy0 : 0 ≤ ∑ i ∈ I, ∑ j ∈ J, if E i j then y j ^ 2 else 0 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_refl _
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  calc (∑ i ∈ I, ∑ j ∈ J, if E i j then x i * y j else 0) ^ 2
      ≤ (∑ i ∈ I, ∑ j ∈ J, if E i j then x i ^ 2 else 0) *
          (∑ i ∈ I, ∑ j ∈ J, if E i j then y j ^ 2 else 0) := hS
    _ ≤ ((D : ℝ) * ∑ i ∈ I, x i ^ 2) * ((D : ℝ) * ∑ j ∈ J, y j ^ 2) :=
        mul_le_mul hx hy hPy0 (mul_nonneg hD hX)
    _ = (D : ℝ) ^ 2 * (∑ i ∈ I, x i ^ 2) * (∑ j ∈ J, y j ^ 2) := by ring

end PxRectangle

#print axioms PxRectangle.triangle_split
#print axioms PxRectangle.rectangle_bound
