import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MassBounded: numerical determinant descent on a bounded disc

An abstract formalization of the numerical part of the descent in the
proof of Proposition `boundedpair`.  The categorical inputs (finiteness of
charges giving the determinant floors, the cone lemma giving the mass
inequality, and the terminal Hom bound) are isolated as explicit
hypotheses.  No termination hypothesis on the descent is assumed:
termination is derived from the determinant floor on the larger disc.
-/

namespace MassBounded

open Finset

/-- An abstract branching descent system.  Each state has mass `x ≥ 0`,
positive determinant `d` and value `h ≥ 0`.  A nonterminal state `s` has
`n s ≥ 2` children `ch s i` (a finite list, indexed by `Fin (n s)`), with
total child mass at most `x s + r`, total child determinant equal to `d s`,
and `h s ≤ 1 + ∑ h(children)`. -/
structure System (S : Type*) where
  x : S → ℝ
  d : S → ℝ
  h : S → ℝ
  T : S → Prop
  n : S → ℕ
  ch : (s : S) → Fin (n s) → S
  r : ℝ
  x_nonneg : ∀ s, 0 ≤ x s
  d_pos : ∀ s, 0 < d s
  h_nonneg : ∀ s, 0 ≤ h s
  two_le : ∀ s, ¬ T s → 2 ≤ n s
  mass_sum : ∀ s, ¬ T s → ∑ i, x (ch s i) ≤ x s + r
  det_sum : ∀ s, ¬ T s → ∑ i, d (ch s i) = d s
  h_le : ∀ s, ¬ T s → h s ≤ 1 + ∑ i, h (ch s i)

variable {S : Type*}

lemma other_index {m : ℕ} (i : Fin m) (hm : 2 ≤ m) : ∃ j : Fin m, j ≠ i := by
  by_cases h : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro e
    have h2 : (1:ℕ) = i.val := congrArg Fin.val e
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro e
    have h2 : (0:ℕ) = i.val := congrArg Fin.val e
    exact h h2.symm

lemma pair_le_sum {m : ℕ} (f : Fin m → ℝ) (hf : ∀ k, 0 ≤ f k) {i j : Fin m}
    (hij : j ≠ i) : f i + f j ≤ ∑ k, f k := by
  have h1 : f i + ∑ k ∈ univ.erase i, f k = ∑ k, f k := add_sum_erase _ _ (mem_univ i)
  have h2 : f j ≤ ∑ k ∈ univ.erase i, f k :=
    single_le_sum (fun k _ => hf k) (mem_erase.mpr ⟨hij, mem_univ j⟩)
  linarith

/-- The potential `x + (r/η) d` does not increase from a nonterminal state
to any of its children, given the floor `η` on the disc of radius `r`. -/
theorem potential_le (D : System S) {η : ℝ} (hr : 0 < D.r) (hη : 0 < η)
    (hfl : ∀ s, D.x s ≤ D.r → η ≤ D.d s) (s : S) (hs : ¬ D.T s) (i : Fin (D.n s)) :
    D.x (D.ch s i) + D.r / η * D.d (D.ch s i) ≤ D.x s + D.r / η * D.d s := by
  obtain ⟨j, hj⟩ := other_index i (D.two_le s hs)
  have hx2 : D.x (D.ch s i) + D.x (D.ch s j) ≤ ∑ k, D.x (D.ch s k) :=
    pair_le_sum (fun k => D.x (D.ch s k)) (fun k => D.x_nonneg _) hj
  have hd2 : D.d (D.ch s i) + D.d (D.ch s j) ≤ ∑ k, D.d (D.ch s k) :=
    pair_le_sum (fun k => D.d (D.ch s k)) (fun k => (D.d_pos _).le) hj
  have hms := D.mass_sum s hs
  have hds := D.det_sum s hs
  have hc : 0 ≤ D.r / η := div_nonneg hr.le hη.le
  have hxjn := D.x_nonneg (D.ch s j)
  have hdjp := D.d_pos (D.ch s j)
  by_cases hcase : D.x (D.ch s i) ≤ D.x s
  · have h0 : D.d (D.ch s i) ≤ D.d s := by linarith
    have := mul_le_mul_of_nonneg_left h0 hc
    linarith
  · push_neg at hcase
    have hxr : D.x (D.ch s j) ≤ D.r := by linarith
    have hηj := hfl _ hxr
    have hdle : D.d (D.ch s i) ≤ D.d s - η := by linarith
    have h1 := mul_le_mul_of_nonneg_left hdle hc
    have hcancel : D.r / η * η = D.r := by
      rw [div_mul_eq_mul_div, mul_div_assoc, div_self hη.ne', mul_one]
    have h2 : D.r / η * (D.d s - η) = D.r / η * D.d s - D.r := by
      rw [mul_sub, hcancel]
    linarith

/-- Tree-cost bound by induction on `N` with `d ≤ N η'`. -/
theorem bound_aux (D : System S) {η η' H : ℝ} (hr : 0 < D.r) (hη : 0 < η) (hη' : 0 < η')
    (hfl : ∀ s, D.x s ≤ D.r → η ≤ D.d s)
    (hfl' : ∀ s, D.x s ≤ D.r + D.r ^ 3 / η → η' ≤ D.d s)
    (hterm : ∀ s, D.T s → D.x s ≤ D.r + D.r ^ 3 / η → D.h s ≤ H) :
    ∀ N : ℕ, ∀ s, D.x s + D.r / η * D.d s ≤ D.r + D.r ^ 3 / η → D.d s ≤ N * η' →
      η' * D.h s ≤ (2 * D.d s - η') * (max H 0 + 1) := by
  have hc : 0 ≤ D.r / η := div_nonneg hr.le hη.le
  have hK1 : 1 ≤ max H 0 + 1 := by have := le_max_right H 0; linarith
  have hHK : H ≤ max H 0 + 1 := by have := le_max_left H 0; linarith
  have hxR : ∀ s, D.x s + D.r / η * D.d s ≤ D.r + D.r ^ 3 / η →
      D.x s ≤ D.r + D.r ^ 3 / η := by
    intro s hs
    have := mul_nonneg hc (D.d_pos s).le
    linarith
  intro N
  induction N with
  | zero =>
    intro s _ hd
    rw [Nat.cast_zero, zero_mul] at hd
    have := D.d_pos s
    linarith
  | succ N ih =>
    intro s hP hd
    rw [Nat.cast_succ] at hd
    have hdη : η' ≤ D.d s := hfl' s (hxR s hP)
    by_cases hT : D.T s
    · have h1 : D.h s ≤ H := hterm s hT (hxR s hP)
      have h2 := mul_le_mul_of_nonneg_left h1 hη'.le
      have h3 := mul_le_mul_of_nonneg_left hHK hη'.le
      have h4 : 0 ≤ (D.d s - η') * (max H 0 + 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have hPc : ∀ i, D.x (D.ch s i) + D.r / η * D.d (D.ch s i) ≤ D.r + D.r ^ 3 / η :=
        fun i => le_trans (potential_le D hr hη hfl s hT i) hP
      have hdc : ∀ i, D.d (D.ch s i) ≤ N * η' := by
        intro i
        obtain ⟨j, hj⟩ := other_index i (D.two_le s hT)
        have h1 : D.d (D.ch s i) + D.d (D.ch s j) ≤ ∑ k, D.d (D.ch s k) :=
          pair_le_sum (fun k => D.d (D.ch s k)) (fun k => (D.d_pos _).le) hj
        have h2 := D.det_sum s hT
        have h3 : η' ≤ D.d (D.ch s j) := hfl' _ (hxR _ (hPc j))
        linarith
      have hsum : ∑ i, η' * D.h (D.ch s i) ≤
          ∑ i, (2 * D.d (D.ch s i) - η') * (max H 0 + 1) :=
        Finset.sum_le_sum (fun i _ => ih (D.ch s i) (hPc i) (hdc i))
      have hrw : ∀ i, (2 * D.d (D.ch s i) - η') * (max H 0 + 1) =
          2 * (max H 0 + 1) * D.d (D.ch s i) - η' * (max H 0 + 1) := fun i => by ring
      have e1 : ∑ i, (2 * D.d (D.ch s i) - η') * (max H 0 + 1) =
          ∑ i, (2 * (max H 0 + 1) * D.d (D.ch s i) - η' * (max H 0 + 1)) :=
        Finset.sum_congr rfl (fun i _ => hrw i)
      have e2 : ∑ i, (2 * (max H 0 + 1) * D.d (D.ch s i) - η' * (max H 0 + 1)) =
          2 * (max H 0 + 1) * ∑ i, D.d (D.ch s i) - (D.n s : ℝ) * (η' * (max H 0 + 1)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
      rw [e1, e2, D.det_sum s hT] at hsum
      have hn : (2:ℝ) ≤ (D.n s : ℝ) := by exact_mod_cast D.two_le s hT
      have hηK : 0 ≤ η' * (max H 0 + 1) := mul_nonneg hη'.le (by linarith)
      have h5 := mul_le_mul_of_nonneg_right hn hηK
      have h6 := mul_le_mul_of_nonneg_left (D.h_le s hT) hη'.le
      have h7 : η' * (1 + ∑ i, D.h (D.ch s i)) = η' + ∑ i, η' * D.h (D.ch s i) := by
        rw [mul_add, mul_one, Finset.mul_sum]
      have h8 := mul_le_mul_of_nonneg_left hK1 hη'.le
      linarith

-- Scope: full numerical descent.  Hypotheses: determinant floor `η` on the
-- disc of radius `r` (`hfl`), floor `η'` on the disc of radius
-- `R = r + r^3/η` (`hfl'`), and terminal bound `H` on that disc (`hterm`);
-- these isolate the finiteness / cone / Hom-bound inputs of the manuscript.
-- Conclusion: every root with `x ≤ r`, `d ≤ r^2` has
-- `h ≤ (2 r^2 - η') (max H 0 + 1) / η'`.  No termination is assumed.
theorem uniform_h_bound (D : System S) {η η' H : ℝ} (hr : 0 < D.r) (hη : 0 < η)
    (hη' : 0 < η')
    (hfl : ∀ s, D.x s ≤ D.r → η ≤ D.d s)
    (hfl' : ∀ s, D.x s ≤ D.r + D.r ^ 3 / η → η' ≤ D.d s)
    (hterm : ∀ s, D.T s → D.x s ≤ D.r + D.r ^ 3 / η → D.h s ≤ H) :
    ∀ s, D.x s ≤ D.r → D.d s ≤ D.r ^ 2 →
      D.h s ≤ (2 * D.r ^ 2 - η') * (max H 0 + 1) / η' := by
  intro s hx hd
  obtain ⟨N, hN⟩ := Archimedean.arch (D.d s) hη'
  rw [nsmul_eq_mul] at hN
  have hc : 0 ≤ D.r / η := div_nonneg hr.le hη.le
  have hP : D.x s + D.r / η * D.d s ≤ D.r + D.r ^ 3 / η := by
    have h1 := mul_le_mul_of_nonneg_left hd hc
    have e : D.r / η * D.r ^ 2 = D.r ^ 3 / η := by ring
    linarith
  have hclaim := bound_aux D hr hη hη' hfl hfl' hterm N s hP hN
  have hK : 0 ≤ max H 0 + 1 := by have := le_max_right H 0; linarith
  have h2 : (2 * D.d s - η') * (max H 0 + 1) ≤ (2 * D.r ^ 2 - η') * (max H 0 + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hK
  have hB : η' * ((2 * D.r ^ 2 - η') * (max H 0 + 1) / η') =
      (2 * D.r ^ 2 - η') * (max H 0 + 1) := by
    rw [mul_comm η', div_mul_eq_mul_div, mul_div_assoc, div_self hη'.ne', mul_one]
  apply le_of_mul_le_mul_left _ hη'
  rw [hB]
  linarith

end MassBounded

#print axioms MassBounded.uniform_h_bound
