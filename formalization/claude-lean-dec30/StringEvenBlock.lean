import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# StringEvenBlock

`p N i b` is the primitive-part coefficient (1) on a Lefschetz string, with `z = -b`.

`gamma N i b` is the lowering coefficient given by formula (2).

The cohomological input is not formalized. That input says the primitive part acts on the
strings `w`, `u` of `Y × ℙ¹` by the scalars `p_{N+1,i}`, `p_{N-1,i-1}`. We formalize the
linear-algebra derivation of (2) from the two basis vectors
`w_i = v_i + i v_{i-1}t` and `u_{i-1} = v_i + (i-N) v_{i-1}t`, given those actions.
-/

namespace StringEvenBlock

/-- Equation (1) with `z = -b`. -/
def p (N i : ℕ) (b : ℚ) : ℚ :=
  (1 - (-b) ^ N) / ((N : ℚ) * (1 - (-b))) * (-b) ^ (-(i : ℤ))

/-- Formula (2). -/
def gamma (N i : ℕ) (b : ℚ) : ℚ :=
  (i : ℚ) * ((N : ℚ) - i) / N * (p (N + 1) i b - p (N - 1) (i - 1) b)

theorem p_eq (N i : ℕ) (b : ℚ) :
    p N i b = (1 - (-b) ^ N) / ((N : ℚ) * (1 + b)) / (-b) ^ i := by
  unfold p
  rw [zpow_neg, zpow_natCast, sub_neg_eq_add, div_eq_mul_inv _ ((-b) ^ i)]

theorem combo {V : Type*} [AddCommGroup V] [Module ℚ V] (v vt : V) (x y s t : ℚ) :
    x • (v + s • vt) + y • (v + t • vt) = (x + y) • v + (x * s + y * t) • vt := by
  rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]
  abel

/-- `v_i = ((N-i) w_i + i u_{i-1}) / N`. -/
theorem string_split {V : Type*} [AddCommGroup V] [Module ℚ V] (n i : ℚ) (hn : n ≠ 0)
    (v vt : V) :
    v = (n⁻¹ * (n - i)) • (v + i • vt) + (n⁻¹ * i) • (v + (i - n) • vt) := by
  rw [combo]
  have h1 : n⁻¹ * (n - i) + n⁻¹ * i = 1 := by
    rw [← mul_add, sub_add_cancel, inv_mul_cancel₀ hn]
  have h2 : n⁻¹ * (n - i) * i + n⁻¹ * i * (i - n) = 0 := by ring
  rw [h1, h2, one_smul, zero_smul, add_zero]

-- Scope: the derivation of (2). Suppose the operator acts by `a` on `w_i` and by `c` on
-- `u_{i-1}`. Then the coefficient of `v_{i-1} t` in the image of `v_i` is `i(N-i)/N (a - c)`.
theorem lowering_coeff {V : Type*} [AddCommGroup V] [Module ℚ V] (n i a c : ℚ) (v vt : V) :
    ((n⁻¹ * (n - i)) * a) • (v + i • vt) + ((n⁻¹ * i) * c) • (v + (i - n) • vt)
      = (n⁻¹ * ((n - i) * a + i * c)) • v + (i * (n - i) / n * (a - c)) • vt := by
  rw [combo]
  have h : ∀ α α' β β' : ℚ, α = α' → β = β' → α • v + β • vt = α' • v + β' • vt := by
    intro α α' β β' h1 h2
    rw [h1, h2]
  exact h _ _ _ _ (by ring) (by ring)

theorem pow_lt_one_aux {b : ℚ} (hb : 0 < b) (h1 : b < 1) : ∀ n : ℕ, b ^ (n + 1) < 1
  | 0 => by simpa using h1
  | n + 1 => by
      have ih := pow_lt_one_aux hb h1 n
      have hp : 0 < b ^ (n + 1) := pow_pos hb _
      rw [pow_succ]
      nlinarith

theorem one_lt_pow_aux {b : ℚ} (h1 : 1 < b) : ∀ n : ℕ, 1 < b ^ (n + 1)
  | 0 => by simpa using h1
  | n + 1 => by
      have ih := one_lt_pow_aux h1 n
      rw [pow_succ]
      nlinarith

theorem diff_eq (n j : ℕ) (b : ℚ) (hb : 0 < b) :
    p (n + 3) (j + 1) b - p (n + 1) j b
      = ((-b) ^ (j + 1) * (1 + b))⁻¹ *
        ((1 - (-b) ^ (n + 3)) / ((n : ℚ) + 3) + b * (1 - (-b) ^ (n + 1)) / ((n : ℚ) + 1)) := by
  rw [p_eq, p_eq]
  have hb' : b ≠ 0 := ne_of_gt hb
  have hnb : -b ≠ 0 := neg_ne_zero.mpr hb'
  have h1 : (1 : ℚ) + b ≠ 0 := ne_of_gt (by linarith)
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have h3 : (n : ℚ) + 3 ≠ 0 := ne_of_gt (by linarith)
  have h4 : (n : ℚ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : (-b) ^ j ≠ 0 := pow_ne_zero _ hnb
  push_cast
  rw [pow_succ (-b) j]
  generalize (-b) ^ j = x at h2 ⊢
  generalize (-b) ^ (n + 3) = A
  generalize (-b) ^ (n + 1) = B
  field_simp
  ring

-- Scope: main result. For b > 0, N ≥ 2 and 1 ≤ i < N, the coefficient (2) is nonzero iff
-- b ≠ 1 or N is even. The proof derives this directly and does not use the sign argument.
theorem gamma_ne_zero_iff (N i : ℕ) (b : ℚ) (hb : 0 < b) (hN : 2 ≤ N) (hi1 : 1 ≤ i)
    (hiN : i < N) : gamma N i b ≠ 0 ↔ (b ≠ 1 ∨ Even N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hjn : j ≤ n := by omega
  have e1 : n + 2 + 1 = n + 3 := rfl
  have e2 : n + 2 - 1 = n + 1 := by omega
  have e3 : j + 1 - 1 = j := by omega
  unfold gamma
  rw [e1, e2, e3, diff_eq n j b hb]
  have hnb : -b ≠ 0 := neg_ne_zero.mpr (ne_of_gt hb)
  have h1 : (1 : ℚ) + b ≠ 0 := ne_of_gt (by linarith)
  have hK : ((-b) ^ (j + 1) * (1 + b))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero _ hnb) h1)
  have hjn' : (j : ℚ) ≤ n := by exact_mod_cast hjn
  have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hC : ((j + 1 : ℕ) : ℚ) * (((n + 2 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)) / ((n + 2 : ℕ) : ℚ)
      ≠ 0 := by
    push_cast
    refine div_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h <;> linarith
  rw [mul_ne_zero_iff, mul_ne_zero_iff, and_iff_right hC, and_iff_right hK]
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have ho1 : Odd (n + 1) := ⟨k, by omega⟩
    have ho3 : Odd (n + 3) := ⟨k + 1, by omega⟩
    have hE : Even (n + 2) := ⟨k + 1, by omega⟩
    rw [ho1.neg_pow, ho3.neg_pow]
    simp only [hE, or_true, iff_true]
    apply ne_of_gt
    have hp1 : 0 < b ^ (n + 1) := pow_pos hb _
    have hp3 : 0 < b ^ (n + 3) := pow_pos hb _
    apply add_pos
    · apply div_pos <;> linarith
    · exact div_pos (mul_pos hb (by linarith)) (by linarith)
  · obtain ⟨k, hk⟩ := hn
    have he1 : Even (n + 1) := ⟨k + 1, by omega⟩
    have he3 : Even (n + 3) := ⟨k + 2, by omega⟩
    have hE : ¬ Even (n + 2) := fun ⟨r, hr⟩ => by omega
    rw [he1.neg_pow, he3.neg_pow]
    simp only [hE, or_false]
    constructor
    · intro h hb1
      apply h
      rw [hb1]
      simp
    · intro hb1
      rcases lt_or_gt_of_ne hb1 with hlt | hgt
      · apply ne_of_gt
        have q1 : b ^ (n + 1) < 1 := pow_lt_one_aux hb hlt n
        have q3 : b ^ (n + 3) < 1 := pow_lt_one_aux hb hlt (n + 2)
        apply add_pos
        · apply div_pos <;> linarith
        · exact div_pos (mul_pos hb (by linarith)) (by linarith)
      · apply ne_of_lt
        have q1 : 1 < b ^ (n + 1) := one_lt_pow_aux hgt n
        have q3 : 1 < b ^ (n + 3) := one_lt_pow_aux hgt (n + 2)
        exact add_neg (div_neg_of_neg_of_pos (by linarith) (by linarith))
          (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb (by linarith)) (by linarith))

end StringEvenBlock

-- Linear-algebra derivation of formula (2) from the two basis vectors
#print axioms StringEvenBlock.lowering_coeff
-- Decomposition v_i = ((N-i) w_i + i u_{i-1}) / N
#print axioms StringEvenBlock.string_split
-- Nonvanishing criterion: gamma ≠ 0 ↔ b ≠ 1 ∨ Even N, for b > 0, N ≥ 2, 1 ≤ i < N
#print axioms StringEvenBlock.gamma_ne_zero_iff
