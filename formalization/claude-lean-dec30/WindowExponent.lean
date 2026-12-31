import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Module `WindowExponent`: only the exponent arithmetic of the single-curve
criterion (§4 and the table of §7). No geometric or cohomological statement
is formalized here.
-/

namespace WindowExponent

/-- `A_D`: `A (2k) = (k+1) 2^(k-1)`, `A (2k+1) = (k+1) 2^k`. -/
def A (D : ℕ) : ℕ :=
  if D % 2 = 0 then (D / 2 + 1) * 2 ^ (D / 2 - 1) else (D / 2 + 1) * 2 ^ (D / 2)

/-- `e_1 = 1`, `e_(i+1) = 2 + (i-1) e_i` (the value `e 0` is an unused dummy). -/
def e : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (i + 2) => 2 + i * e (i + 1)

theorem A_even (k : ℕ) : A (2 * k) = (k + 1) * 2 ^ (k - 1) := by
  have h : 2 * k / 2 = k := by omega
  unfold A
  rw [if_pos (show 2 * k % 2 = 0 by omega), h]

theorem A_odd (k : ℕ) : A (2 * k + 1) = (k + 1) * 2 ^ k := by
  have h : (2 * k + 1) / 2 = k := by omega
  unfold A
  rw [if_neg (show ¬ ((2 * k + 1) % 2 = 0) by omega), h]

/-- Monotonicity of `t ↦ (D - t) 2^t` packaged as a two-step induction. -/
theorem aux (n : ℕ) : ∀ r : ℕ,
    (r + 1 + n) * 2 ^ r ≤ A (2 * r + 1 + n) ∧ (r + 2 + n) * 2 ^ r ≤ A (2 * r + 2 + n) := by
  induction n with
  | zero =>
    intro r
    constructor
    · apply le_of_eq
      rw [show 2 * r + 1 + 0 = 2 * r + 1 by omega, A_odd] <;> ring
    · apply le_of_eq
      rw [show 2 * r + 2 + 0 = 2 * (r + 1) by omega, A_even, show r + 1 - 1 = r by omega] <;> ring
  | succ n ih =>
    intro r
    constructor
    · have h := (ih r).2
      rw [show r + 1 + (n + 1) = r + 2 + n by omega,
        show 2 * r + 1 + (n + 1) = 2 * r + 2 + n by omega]
      exact h
    · have h := (ih (r + 1)).1
      rw [show 2 * (r + 1) + 1 + n = 2 * r + 2 + (n + 1) by omega] at h
      refine le_trans ?_ h
      calc (r + 2 + (n + 1)) * 2 ^ r ≤ ((r + 1 + 1 + n) * 2) * 2 ^ r :=
            Nat.mul_le_mul (by omega) le_rfl
        _ = (r + 1 + 1 + n) * 2 ^ (r + 1) := by ring

theorem key (r s : ℕ) (h : r < s) : s * 2 ^ r ≤ A (r + s) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = r + 1 + n := ⟨s - r - 1, by omega⟩
  have := (aux n r).1
  rw [show r + (r + 1 + n) = 2 * r + 1 + n by omega]
  exact this

-- Scope: the universal upper bound min(r 2^(D-r), (D-r) 2^r) ≤ A_D for 1 ≤ r < D, r ≠ D-r.
theorem min_exponent_le (D r : ℕ) (_hD : 2 ≤ D) (_hr : 1 ≤ r) (_hrD : r < D)
    (hne : r ≠ D - r) :
    min (r * 2 ^ (D - r)) ((D - r) * 2 ^ r) ≤ A D := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := key r (D - r) h
    rw [show r + (D - r) = D by omega] at this
    exact le_trans (min_le_right _ _) this
  · have := key (D - r) r h
    rw [show D - r + r = D by omega] at this
    exact le_trans (min_le_left _ _) this

-- Scope: the endpoint exponent D lies below A_D.
theorem le_A (D : ℕ) (hD : 2 ≤ D) : D ≤ A D := by
  have := key 0 D (by omega)
  simpa using this

-- Scope: sharpness for D ≥ 3: some admissible r attains A_D.
theorem sharp (D : ℕ) (hD : 3 ≤ D) :
    ∃ r, 1 ≤ r ∧ r < D ∧ r ≠ D - r ∧ min (r * 2 ^ (D - r)) ((D - r) * 2 ^ r) = A D := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' D
  · subst hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    refine ⟨j + 1, by omega, by omega, by omega, ?_⟩
    rw [show 2 * (j + 2) - (j + 1) = j + 3 by omega, A_even (j + 2),
      show j + 2 - 1 = j + 1 by omega, show j + 2 + 1 = j + 3 by omega]
    apply min_eq_right
    calc (j + 3) * 2 ^ (j + 1) ≤ ((j + 1) * 4) * 2 ^ (j + 1) := Nat.mul_le_mul (by omega) le_rfl
      _ = (j + 1) * 2 ^ (j + 3) := by ring
  · subst hk
    refine ⟨k, by omega, by omega, by omega, ?_⟩
    rw [show 2 * k + 1 - k = k + 1 by omega, A_odd k]
    apply min_eq_right
    calc (k + 1) * 2 ^ k ≤ (k * 2) * 2 ^ k := Nat.mul_le_mul (by omega) le_rfl
      _ = k * 2 ^ (k + 1) := by ring

-- Scope: D = 2: no admissible r exists, and the envelope is the endpoint value A_2 = 2 = D.
theorem sharp_two : (∀ r, 1 ≤ r → r < 2 → r = 2 - r) ∧ A 2 = 2 := by
  refine ⟨fun r h1 h2 => by omega, by decide⟩

theorem e_lower : ∀ i, 2 ^ i ≤ e (i + 1) := by
  have he2 : e 2 = 2 := rfl
  intro i
  induction i with
  | zero => show 1 ≤ e 1; exact le_refl 1
  | succ i ih =>
    show 2 ^ (i + 1) ≤ 2 + i * e (i + 1)
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with h | h | h
    · subst h; norm_num
    · subst h; norm_num [he2]
    · calc 2 ^ (i + 1) = 2 * 2 ^ i := by ring
        _ ≤ i * e (i + 1) := Nat.mul_le_mul h ih
        _ ≤ 2 + i * e (i + 1) := Nat.le_add_left _ _

-- Scope: D e_D > 2 A_D for D ≥ 3.
theorem De_gt (D : ℕ) (hD : 3 ≤ D) : 2 * A D < D * e D := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' D
  · subst hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have he := e_lower (2 * j + 3)
    rw [show 2 * j + 3 + 1 = 2 * (j + 2) by omega] at he
    rw [A_even (j + 2), show j + 2 - 1 = j + 1 by omega]
    calc 2 * ((j + 2 + 1) * 2 ^ (j + 1)) = (j + 3) * 2 ^ (j + 2) := by ring
      _ ≤ (j + 3) * 2 ^ (2 * j + 3) :=
          Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < (2 * (j + 2)) * 2 ^ (2 * j + 3) :=
          mul_lt_mul_of_pos_right (by omega) (pow_pos (by norm_num) _)
      _ ≤ 2 * (j + 2) * e (2 * (j + 2)) := Nat.mul_le_mul le_rfl he
  · subst hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have he := e_lower (2 * (j + 1))
    rw [A_odd (j + 1)]
    calc 2 * ((j + 1 + 1) * 2 ^ (j + 1)) = (j + 2) * 2 ^ (j + 2) := by ring
      _ ≤ (j + 2) * 2 ^ (2 * (j + 1)) :=
          Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ < (2 * (j + 1) + 1) * 2 ^ (2 * (j + 1)) :=
          mul_lt_mul_of_pos_right (by omega) (pow_pos (by norm_num) _)
      _ ≤ (2 * (j + 1) + 1) * e (2 * (j + 1) + 1) := Nat.mul_le_mul le_rfl he

-- Scope: D e_D ≥ 2 A_D for D ≥ 2 (equality at D = 2).
theorem De_ge (D : ℕ) (hD : 2 ≤ D) : 2 * A D ≤ D * e D := by
  rcases (by omega : D = 2 ∨ 3 ≤ D) with h | h
  · subst h; decide
  · exact le_of_lt (De_gt D h)

end WindowExponent

#print axioms WindowExponent.min_exponent_le
#print axioms WindowExponent.le_A
#print axioms WindowExponent.sharp
#print axioms WindowExponent.sharp_two
#print axioms WindowExponent.De_gt
#print axioms WindowExponent.De_ge
