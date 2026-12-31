import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace StringRecurrence

/-- The explicit sequence `d_i` exactly as in the draft. -/
def d (b : ℚ) (N : ℕ) (i : ℕ) : ℚ :=
  (b ^ i + (-1) ^ i * (-1 + ((i : ℚ) / N) * (1 - (-b) ^ N))) / (1 + b) ^ 2

/-- Numerator of `d`. -/
def num (b : ℚ) (N i : ℕ) : ℚ :=
  b ^ i + (-1) ^ i * (-1 + ((i : ℚ) / N) * (1 - (-b) ^ N))

lemma d_eq (b : ℚ) (N i : ℕ) : d b N i = num b N i / (1 + b) ^ 2 := rfl

theorem d_zero (b : ℚ) (N : ℕ) : d b N 0 = 0 := by
  unfold d; norm_num

theorem d_N (b : ℚ) (N : ℕ) (hN : 1 ≤ N) : d b N N = 0 := by
  have hN' : (N : ℚ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hdiv : (N : ℚ) / N = 1 := div_self hN'
  have hsq : ((-1 : ℚ)) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
  unfold d
  rw [div_eq_zero_iff]
  left
  rw [hdiv, neg_pow b N]
  linear_combination (-(b ^ N)) * hsq

/-- The recurrence holds for every `i` (in particular for `i + 2 ≤ N`). -/
theorem d_rec (b : ℚ) (hb : 0 < b) (N i : ℕ) :
    d b N i + 2 * d b N (i + 1) + d b N (i + 2) = b ^ i := by
  have h1 : (1 + b) ^ 2 ≠ 0 := pow_ne_zero _ (show (0 : ℚ) < 1 + b by linarith).ne'
  have hnum : num b N i + 2 * num b N (i + 1) + num b N (i + 2) = b ^ i * (1 + b) ^ 2 := by
    unfold num; push_cast; ring
  calc d b N i + 2 * d b N (i + 1) + d b N (i + 2)
        = (num b N i + 2 * num b N (i + 1) + num b N (i + 2)) / (1 + b) ^ 2 := by
          simp only [d_eq]; ring
    _ = b ^ i := by rw [hnum, mul_div_assoc, div_self h1, mul_one]

theorem d_rec_internal (b : ℚ) (hb : 0 < b) (N i : ℕ) (_hi : i + 2 ≤ N) :
    d b N i + 2 * d b N (i + 1) + d b N (i + 2) = b ^ i := d_rec b hb N i

/-- Homogeneous recurrence: solutions with `f 0 = 0` are `(-1)^(i+1) * i * f 1`. -/
theorem hom_sol (f : ℕ → ℚ) (N : ℕ) (h0 : f 0 = 0)
    (hrec : ∀ i, i + 2 ≤ N → f i + 2 * f (i + 1) + f (i + 2) = 0) :
    ∀ i, i ≤ N → f i = (-1) ^ (i + 1) * (i : ℚ) * f 1 := by
  have key : ∀ i, i + 1 ≤ N → f i = (-1) ^ (i + 1) * (i : ℚ) * f 1 ∧
      f (i + 1) = (-1) ^ (i + 1 + 1) * ((i + 1 : ℕ) : ℚ) * f 1 := by
    intro i
    induction i with
    | zero => intro _; exact ⟨by simp [h0], by norm_num⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hr : f j + 2 * f (j + 1) + f (j + 1 + 1) = 0 := hrec j (by omega)
      refine ⟨h2, ?_⟩
      have this : f (j + 1 + 1) = -f j - 2 * f (j + 1) := by linarith
      rw [this, h1, h2]
      push_cast
      ring
  intro i hi
  cases i with
  | zero => simp [h0]
  | succ j => exact (key j hi).2

/-- Uniqueness: any sequence with the boundary conditions and recurrence equals `d` on `0..N`. -/
theorem unique (b : ℚ) (hb : 0 < b) (N : ℕ) (hN : 1 ≤ N) (e : ℕ → ℚ)
    (he0 : e 0 = 0) (heN : e N = 0)
    (hrec : ∀ i, i + 2 ≤ N → e i + 2 * e (i + 1) + e (i + 2) = b ^ i) :
    ∀ i, i ≤ N → e i = d b N i := by
  have hsol := hom_sol (fun i => e i - d b N i) N (by simp [he0, d_zero]) (by
    intro i hi
    show e i - d b N i + 2 * (e (i + 1) - d b N (i + 1)) + (e (i + 2) - d b N (i + 2)) = 0
    have h1 := hrec i hi
    have h2 := d_rec b hb N i
    linarith)
  have hNq : (N : ℚ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hc : (-1 : ℚ) ^ (N + 1) * (N : ℚ) * (e 1 - d b N 1) = 0 := by
    have h' : e N - d b N N = (-1) ^ (N + 1) * (N : ℚ) * (e 1 - d b N 1) := hsol N le_rfl
    rw [heN, d_N b N hN] at h'
    linarith
  have hf1 : e 1 - d b N 1 = 0 := by
    rcases mul_eq_zero.mp hc with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (pow_ne_zero _ (by norm_num))
      · exact absurd h' hNq
    · exact h
  intro i hi
  have h' : e i - d b N i = (-1) ^ (i + 1) * (i : ℚ) * (e 1 - d b N 1) := hsol i hi
  rw [hf1, mul_zero] at h'
  linarith

/-- Vanishing criterion (valid for every `i`, in particular internal ones). -/
theorem d_eq_zero_iff (b : ℚ) (hb : 0 < b) (N : ℕ) (hN : 1 ≤ N) (i : ℕ) :
    d b N i = 0 ↔ (N : ℚ) * (-b) ^ i = ((N : ℚ) - i) + (i : ℚ) * (-b) ^ N := by
  have h1 : (1 + b) ^ 2 ≠ 0 := pow_ne_zero _ (show (0 : ℚ) < 1 + b by linarith).ne'
  have hN' : (N : ℚ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hsq : ((-1 : ℚ)) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
  have hNi : (N : ℚ) * ((i : ℚ) / N) = i := by field_simp
  have hneg : (-b) ^ i = (-1) ^ i * b ^ i := neg_pow b i
  have key : (N : ℚ) * (-1) ^ i * num b N i
      = N * (-b) ^ i - (((N : ℚ) - i) + (i : ℚ) * (-b) ^ N) := by
    unfold num
    linear_combination (-(N : ℚ)) * hneg
      + (-(N : ℚ) + (N : ℚ) * ((i : ℚ) / N) * (1 - (-b) ^ N)) * hsq
      + (1 - (-b) ^ N) * hNi
  constructor
  · intro h
    have hn : num b N i = 0 := by
      rw [d_eq] at h
      exact (div_eq_zero_iff.mp h).resolve_right h1
    rw [hn, mul_zero] at key
    linarith
  · intro h
    rw [d_eq, div_eq_zero_iff]
    left
    have hz : (N : ℚ) * (-1) ^ i * num b N i = 0 := by rw [key]; linarith
    rcases mul_eq_zero.mp hz with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hN'
      · exact absurd h'' (pow_ne_zero _ (by norm_num))
    · exact h'

lemma one_lt_pow_aux (x : ℚ) (hx : 1 < x) : ∀ n : ℕ, 1 < x ^ (n + 1) := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ]; nlinarith

lemma pow_lt_one_aux (x : ℚ) (h0 : 0 < x) (hx : x < 1) : ∀ n : ℕ, x ^ (n + 1) < 1 := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ]
    have := pow_pos h0 (n + 1)
    nlinarith

/-- Non-simultaneous vanishing of `d i` and `d (N - i)` for `0 < i < N`, `b > 0`, `b ≠ 1`. -/
theorem not_both_zero (b : ℚ) (hb : 0 < b) (hb1 : b ≠ 1) (N i : ℕ)
    (hi0 : 0 < i) (hiN : i < N) : ¬ (d b N i = 0 ∧ d b N (N - i) = 0) := by
  rintro ⟨h1, h2⟩
  have hN : 1 ≤ N := by omega
  have e1 := (d_eq_zero_iff b hb N hN i).mp h1
  have e2 := (d_eq_zero_iff b hb N hN (N - i)).mp h2
  rw [Nat.cast_sub hiN.le] at e2
  have hadd : i + (N - i) = N := by omega
  have hz : (-b) ^ i * (-b) ^ (N - i) = (-b) ^ N := by rw [← pow_add, hadd]
  have hk : (i : ℚ) ≠ 0 := (Nat.cast_pos.mpr hi0).ne'
  have hnk : (N : ℚ) - i ≠ 0 := by
    have : (i : ℚ) < N := by exact_mod_cast hiN
    exact (sub_pos.mpr this).ne'
  have hprod : (i : ℚ) * ((N : ℚ) - i) * (((-b) ^ N - 1) * ((-b) ^ N - 1)) = 0 := by
    linear_combination (-((N : ℚ) * (-b) ^ (N - i))) * e1
      - ((N : ℚ) - i + (i : ℚ) * (-b) ^ N) * e2 + (N : ℚ) ^ 2 * hz
  have hw : (-b) ^ N = 1 := by
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hk
      · exact absurd h' hnk
    · rcases mul_eq_zero.mp h with h' | h' <;> linarith
  have hbb : (b * b) ^ N = 1 := by
    have : (b * b) ^ N = (-b) ^ N * (-b) ^ N := by rw [← mul_pow, neg_mul_neg]
    rw [this, hw]; norm_num
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hx0 : 0 < b * b := mul_pos hb hb
  rcases lt_trichotomy (b * b) 1 with h | h | h
  · have := pow_lt_one_aux (b * b) hx0 h M; linarith
  · have hf : (b - 1) * (b + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hf with h' | h'
    · exact hb1 (by linarith)
    · linarith
  · have := one_lt_pow_aux (b * b) h M; linarith

end StringRecurrence

-- Scope: boundary value d 0 = 0.
#print axioms StringRecurrence.d_zero
-- Scope: boundary value d N = 0 for N ≥ 1.
#print axioms StringRecurrence.d_N
-- Scope: recurrence d i + 2 d(i+1) + d(i+2) = b^i (all i, hence i+2 ≤ N).
#print axioms StringRecurrence.d_rec_internal
-- Scope: homogeneous recurrence solutions are (-1)^(i+1) * i * constant.
#print axioms StringRecurrence.hom_sol
-- Scope: uniqueness of the solution on 0..N.
#print axioms StringRecurrence.unique
-- Scope: d i = 0 iff N(-b)^i = (N-i) + i(-b)^N.
#print axioms StringRecurrence.d_eq_zero_iff
-- Scope: d i and d (N-i) do not both vanish for 0<i<N, b>0, b≠1.
#print axioms StringRecurrence.not_both_zero
