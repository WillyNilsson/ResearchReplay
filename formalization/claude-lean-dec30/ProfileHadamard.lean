import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ProfileHadamard

We formalize the linear-algebra core of the "linear obstruction" in the source.
Vectors are finite real arrays `Fin d → ℝ` with squared Euclidean norm
`sqn v = ∑ k, v k ^ 2`.

`H : Fin b → Fin b → ℝ` is a matrix with orthogonal rows of squared norm `b`.
The transformed columns are `col H y j = ∑ i, H i j • y i`, i.e. `T h_j`
where `y i = T e_i` and `h_j = ∑ i, H i j e_i`.

The geometric input from the paper (distortion, `ℓ_p` norms, packing lemma) is
not formalized. It enters only via the scalar bounds `A` and `B` on the
squared Euclidean norms.
-/

namespace ProfileHadamard

open Finset

/-- Squared Euclidean norm of a finite real array. -/
def sqn {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ k, v k ^ 2

/-- Transformed column `T h_j = ∑_i H i j • y_i`. -/
def col {b d : ℕ} (H : Fin b → Fin b → ℝ) (y : Fin b → Fin d → ℝ) (j : Fin b) :
    Fin d → ℝ := fun k => ∑ i, H i j * y i k

lemma sqn_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ sqn v :=
  Finset.sum_nonneg (fun k _ => sq_nonneg (v k))

/-- Scope: Euclidean Hadamard energy identity `b ∑_i |y_i|² = ∑_j |T h_j|²`
for any real `b × b` matrix with orthogonal rows of squared norm `b`
and arbitrary finite real arrays `y_i`. -/
theorem energy {b d : ℕ} (H : Fin b → Fin b → ℝ) (y : Fin b → Fin d → ℝ)
    (hH : ∀ i l, ∑ j, H i j * H l j = if i = l then (b : ℝ) else 0) :
    (b : ℝ) * ∑ i, sqn (y i) = ∑ j, sqn (col H y j) := by
  unfold sqn col
  symm
  calc ∑ j, ∑ k, (∑ i, H i j * y i k) ^ 2
      = ∑ j, ∑ k, ∑ i, ∑ l, H i j * H l j * (y i k * y l k) := by
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => ?_))
        ring
    _ = ∑ k, ∑ j, ∑ i, ∑ l, H i j * H l j * (y i k * y l k) := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, H i j * H l j * (y i k * y l k) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ l, ∑ j, H i j * H l j * (y i k * y l k) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
    _ = ∑ k, ∑ i, ∑ l, (if i = l then (b : ℝ) else 0) * (y i k * y l k) := by
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ =>
          Finset.sum_congr rfl (fun l _ => ?_)))
        rw [← Finset.sum_mul, hH]
    _ = ∑ k, ∑ i, (b : ℝ) * (y i k * y i k) := by
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
        simp [ite_mul, Finset.sum_ite_eq]
    _ = ∑ i, ∑ k, (b : ℝ) * (y i k * y i k) := Finset.sum_comm
    _ = (b : ℝ) * ∑ i, ∑ k, y i k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring

/-- Scope: below-two obstruction (scalar form). If `|y_i|² ≤ A` for all `i`
and `|T h_j|² ≥ B` for all `j`, then `B ≤ b A`. -/
theorem below_two {b d : ℕ} (hb : 0 < b) (H : Fin b → Fin b → ℝ) (y : Fin b → Fin d → ℝ)
    (hH : ∀ i l, ∑ j, H i j * H l j = if i = l then (b : ℝ) else 0)
    (A B : ℝ) (hA : ∀ i, sqn (y i) ≤ A) (hB : ∀ j, B ≤ sqn (col H y j)) :
    B ≤ b * A := by
  have h1 : (b : ℝ) * B ≤ ∑ j, sqn (col H y j) := by
    calc (b : ℝ) * B = ∑ _j : Fin b, B := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hB j)
  have h2 : ∑ i, sqn (y i) ≤ b * A := by
    calc ∑ i, sqn (y i) ≤ ∑ _i : Fin b, A := Finset.sum_le_sum (fun i _ => hA i)
      _ = b * A := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [← energy H y hH] at h1
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have h3 : (b : ℝ) * B ≤ b * (b * A) := le_trans h1 (mul_le_mul_of_nonneg_left h2 hbpos.le)
  exact le_of_mul_le_mul_left h3 hbpos

/-- Scope: above-two obstruction (scalar form). If `|y_i|² ≥ A` for all `i`
and `|T h_j|² ≤ B` for all `j`, then `b A ≤ B`. -/
theorem above_two {b d : ℕ} (hb : 0 < b) (H : Fin b → Fin b → ℝ) (y : Fin b → Fin d → ℝ)
    (hH : ∀ i l, ∑ j, H i j * H l j = if i = l then (b : ℝ) else 0)
    (A B : ℝ) (hA : ∀ i, A ≤ sqn (y i)) (hB : ∀ j, sqn (col H y j) ≤ B) :
    b * A ≤ B := by
  have h1 : ∑ j, sqn (col H y j) ≤ b * B := by
    calc ∑ j, sqn (col H y j) ≤ ∑ _j : Fin b, B := Finset.sum_le_sum (fun j _ => hB j)
      _ = b * B := by simp [Finset.sum_const, nsmul_eq_mul]
  have h2 : (b : ℝ) * A ≤ ∑ i, sqn (y i) := by
    calc (b : ℝ) * A = ∑ _i : Fin b, A := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hA i)
  rw [← energy H y hH] at h1
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have h3 : (b : ℝ) * (b * A) ≤ b * B :=
    le_trans (mul_le_mul_of_nonneg_left h2 hbpos.le) h1
  exact le_of_mul_le_mul_left h3 hbpos

/-- Scope: at least half of the `y_i` have squared norm at most twice the average,
i.e. `b * |y_i|² ≤ 2 ∑_l |y_l|²` holds for at least `b/2` indices. -/
theorem half_small {b d : ℕ} (y : Fin b → Fin d → ℝ) :
    b ≤ 2 * (Finset.univ.filter
      (fun i => (b : ℝ) * sqn (y i) ≤ 2 * ∑ l, sqn (y l))).card := by
  set S := ∑ l, sqn (y l)
  have hle : ∀ i, sqn (y i) ≤ S := fun i =>
    Finset.single_le_sum (fun l _ => sqn_nonneg (y l)) (Finset.mem_univ i)
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun l _ => sqn_nonneg (y l))
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have key : ∀ i, 2 * S * (1 - (if (b : ℝ) * sqn (y i) ≤ 2 * S then (1 : ℝ) else 0))
      ≤ b * sqn (y i) := by
    intro i
    split_ifs with h
    · have := mul_nonneg hb0 (sqn_nonneg (y i))
      nlinarith
    · push_neg at h
      linarith
  have hsum : ∑ i, 2 * S * (1 - (if (b : ℝ) * sqn (y i) ≤ 2 * S then (1 : ℝ) else 0))
      ≤ ∑ i, (b : ℝ) * sqn (y i) := Finset.sum_le_sum (fun i _ => key i)
  have e1 : ∑ i, 2 * S * (1 - (if (b : ℝ) * sqn (y i) ≤ 2 * S then (1 : ℝ) else 0))
      = 2 * S * ((b : ℝ) - ((Finset.univ.filter
          (fun i => (b : ℝ) * sqn (y i) ≤ 2 * S)).card : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole]
    simp
  have e2 : ∑ i, (b : ℝ) * sqn (y i) = b * S := by
    rw [← Finset.mul_sum]
  rw [e1, e2] at hsum
  by_cases hSz : S = 0
  · have hall : Finset.univ.filter (fun i => (b : ℝ) * sqn (y i) ≤ 2 * S) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro i _
      have h1 := hle i
      have h2 := sqn_nonneg (y i)
      have h3 : sqn (y i) = 0 := by linarith
      rw [h3, hSz]
      simp
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
    have hreal : (b : ℝ) ≤ 2 * ((Finset.univ.filter
        (fun i => (b : ℝ) * sqn (y i) ≤ 2 * S)).card : ℝ) := by
      nlinarith
    exact_mod_cast hreal

end ProfileHadamard

#print axioms ProfileHadamard.energy
#print axioms ProfileHadamard.below_two
#print axioms ProfileHadamard.above_two
#print axioms ProfileHadamard.half_small
