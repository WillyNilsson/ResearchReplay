import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Numerical part of the invariance of the Dilworth number `d(C_n) = d(B_0)`
(Section 7, equation (7)): if `h * C(L+r, r) ≤ d * C(L+D+r, r)` for every
natural `L`, then `h ≤ d`.

The argument is completely exact.

* `choose_ratio`: `C(L+D+r, r) * (L+1)^D ≤ C(L+r, r) * (L+1+r)^D`.
  This is proved by induction on `D` using `C(m,r)*(m+1) = C(m+1,r)*(m+1-r)`.
* `pow_bound`: for `r ≤ a`, `a*(a+r)^D ≤ a^(D+1) + D*r*2^D*a^D`.
* `certificate`: if `d < h`, then every `L ≥ d*D*r*2^D + r` violates the inequality.
  This gives an explicit finite witness.
-/

namespace DualGenericBound

/-- Ratio bound for binomial coefficients, by induction on `D`. -/
theorem choose_ratio (L r : ℕ) : ∀ D : ℕ,
    Nat.choose (L + D + r) r * (L + 1) ^ D ≤ Nat.choose (L + r) r * (L + 1 + r) ^ D := by
  intro D
  induction D with
  | zero => simp
  | succ D ih =>
    have e := Nat.choose_mul_succ_eq (L + D + r) r
    have hs : L + D + r + 1 - r = L + D + 1 := by omega
    rw [hs] at e
    rw [show L + (D + 1) + r = L + D + r + 1 by omega]
    have h1 : (L + D + r + 1) * (L + 1) ≤ (L + 1 + r) * (L + D + 1) := by
      nlinarith [Nat.zero_le (r * D)]
    have key : Nat.choose (L + D + r + 1) r * (L + 1) ^ (D + 1) * (L + D + 1)
        ≤ Nat.choose (L + r) r * (L + 1 + r) ^ (D + 1) * (L + D + 1) := by
      calc Nat.choose (L + D + r + 1) r * (L + 1) ^ (D + 1) * (L + D + 1)
          = (Nat.choose (L + D + r + 1) r * (L + D + 1)) * (L + 1) ^ D * (L + 1) := by ring
        _ = Nat.choose (L + D + r) r * ((L + D + r + 1) * (L + 1)) * (L + 1) ^ D := by
            rw [← e]; ring
        _ ≤ Nat.choose (L + D + r) r * ((L + 1 + r) * (L + D + 1)) * (L + 1) ^ D :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
        _ = (Nat.choose (L + D + r) r * (L + 1) ^ D) * (L + 1 + r) * (L + D + 1) := by ring
        _ ≤ (Nat.choose (L + r) r * (L + 1 + r) ^ D) * (L + 1 + r) * (L + D + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
        _ = Nat.choose (L + r) r * (L + 1 + r) ^ (D + 1) * (L + D + 1) := by ring
    exact le_of_mul_le_mul_right key (by omega)

/-- Exact replacement for `(1 + r/a)^D ≈ 1`: for `r ≤ a`,
`a*(a+r)^D ≤ a^(D+1) + D*r*2^D*a^D`. -/
theorem pow_bound (a r : ℕ) (hr : r ≤ a) : ∀ D : ℕ,
    a * (a + r) ^ D ≤ a ^ (D + 1) + D * r * 2 ^ D * a ^ D := by
  intro D
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 1 + D * 2 ^ (D + 1) ≤ (D + 1) * 2 ^ (D + 1) := by
      calc 1 + D * 2 ^ (D + 1) ≤ 2 ^ (D + 1) + D * 2 ^ (D + 1) :=
            Nat.add_le_add_right (Nat.succ_le_of_lt (pow_pos (by norm_num : (0:ℕ) < 2) (D + 1))) _
        _ = (D + 1) * 2 ^ (D + 1) := by ring
    calc a * (a + r) ^ (D + 1) = (a + r) * (a * (a + r) ^ D) := by ring
      _ ≤ (a + r) * (a ^ (D + 1) + D * r * 2 ^ D * a ^ D) := Nat.mul_le_mul_left _ ih
      _ = a ^ (D + 2) + r * a ^ (D + 1) + D * r * 2 ^ D * a ^ (D + 1)
            + D * r * 2 ^ D * (r * a ^ D) := by ring
      _ ≤ a ^ (D + 2) + r * a ^ (D + 1) + D * r * 2 ^ D * a ^ (D + 1)
            + D * r * 2 ^ D * (a * a ^ D) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)) _
      _ = a ^ (D + 2) + r * a ^ (D + 1) * (1 + D * 2 ^ (D + 1)) := by ring
      _ ≤ a ^ (D + 2) + r * a ^ (D + 1) * ((D + 1) * 2 ^ (D + 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
      _ = a ^ (D + 1 + 1) + (D + 1) * r * 2 ^ (D + 1) * a ^ (D + 1) := by ring

/-- Finite certificate: if `d < h`, every `L ≥ d*D*r*2^D + r` violates the inequality. -/
theorem certificate (h d r D : ℕ) (hdh : d < h) (L : ℕ) (hL : d * D * r * 2 ^ D + r ≤ L) :
    d * Nat.choose (L + D + r) r < h * Nat.choose (L + r) r := by
  by_contra hc0
  have hc := not_lt.mp hc0
  have hA := choose_ratio L r D
  have hB := pow_bound (L + 1) r (by omega) D
  have hC : 0 < Nat.choose (L + r) r := Nat.choose_pos (by omega)
  have hP : 0 < (L + 1) ^ D := pow_pos (Nat.succ_pos L) D
  have hd1 : d + 1 ≤ h := Nat.succ_le_of_lt hdh
  have s1 : (d + 1) * Nat.choose (L + r) r * (L + 1) ^ (D + 1)
      ≤ h * Nat.choose (L + r) r * (L + 1) ^ (D + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd1)
  have s2 : h * Nat.choose (L + r) r * (L + 1) ^ (D + 1)
      ≤ d * Nat.choose (L + D + r) r * (L + 1) ^ D * (L + 1) := by
    calc h * Nat.choose (L + r) r * (L + 1) ^ (D + 1)
        = (h * Nat.choose (L + r) r) * ((L + 1) ^ D * (L + 1)) := by ring
      _ ≤ (d * Nat.choose (L + D + r) r) * ((L + 1) ^ D * (L + 1)) :=
          Nat.mul_le_mul_right _ hc
      _ = d * Nat.choose (L + D + r) r * (L + 1) ^ D * (L + 1) := by ring
  have s3 : d * Nat.choose (L + D + r) r * (L + 1) ^ D * (L + 1)
      ≤ d * (Nat.choose (L + r) r * (L + 1 + r) ^ D) * (L + 1) := by
    calc d * Nat.choose (L + D + r) r * (L + 1) ^ D * (L + 1)
        = d * (Nat.choose (L + D + r) r * (L + 1) ^ D) * (L + 1) := by ring
      _ ≤ d * (Nat.choose (L + r) r * (L + 1 + r) ^ D) * (L + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
  have s4 : d * (Nat.choose (L + r) r * (L + 1 + r) ^ D) * (L + 1)
      ≤ d * Nat.choose (L + r) r * ((L + 1) ^ (D + 1) + D * r * 2 ^ D * (L + 1) ^ D) := by
    calc d * (Nat.choose (L + r) r * (L + 1 + r) ^ D) * (L + 1)
        = d * Nat.choose (L + r) r * ((L + 1) * (L + 1 + r) ^ D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hB
  have total := s1.trans (s2.trans (s3.trans s4))
  have e1 : (d + 1) * Nat.choose (L + r) r * (L + 1) ^ (D + 1)
      = d * Nat.choose (L + r) r * (L + 1) ^ (D + 1)
        + Nat.choose (L + r) r * (L + 1) ^ D * (L + 1) := by ring
  have e2 : d * Nat.choose (L + r) r * ((L + 1) ^ (D + 1) + D * r * 2 ^ D * (L + 1) ^ D)
      = d * Nat.choose (L + r) r * (L + 1) ^ (D + 1)
        + Nat.choose (L + r) r * (L + 1) ^ D * (d * D * r * 2 ^ D) := by ring
  rw [e1, e2] at total
  have hle := Nat.le_of_add_le_add_left total
  have hle2 : L + 1 ≤ d * D * r * 2 ^ D := le_of_mul_le_mul_left hle (Nat.mul_pos hC hP)
  generalize d * D * r * 2 ^ D = K at hle2 hL
  omega

/-- Main numerical statement behind (7): the inequality for all `L` forces `h ≤ d`.
Valid for all naturals, including `r = 0`, `D = 0`, `d = 0`. -/
theorem dilworth_numeric (h d r D : ℕ)
    (H : ∀ L : ℕ, h * Nat.choose (L + r) r ≤ d * Nat.choose (L + D + r) r) : h ≤ d := by
  by_contra hc0
  have hc := not_le.mp hc0
  have hcert := certificate h d r D hc (d * D * r * 2 ^ D + r) le_rfl
  exact absurd (H _) (not_le.mpr hcert)

/-- Degenerate case `r = 0`, checked directly at `L = 0`. -/
theorem case_r_zero (h d D : ℕ)
    (H : ∀ L : ℕ, h * Nat.choose (L + 0) 0 ≤ d * Nat.choose (L + D + 0) 0) : h ≤ d := by
  have := H 0
  rw [Nat.choose_zero_right, Nat.choose_zero_right] at this
  omega

/-- Degenerate case `D = 0`, checked directly at `L = 0`. -/
theorem case_D_zero (h d r : ℕ)
    (H : ∀ L : ℕ, h * Nat.choose (L + r) r ≤ d * Nat.choose (L + 0 + r) r) : h ≤ d := by
  have := H 0
  simp only [Nat.zero_add, Nat.add_zero, Nat.choose_self, Nat.mul_one] at this
  exact this

/-- Degenerate case `d = 0`: then `h = 0`. -/
theorem case_d_zero (h r D : ℕ)
    (H : ∀ L : ℕ, h * Nat.choose (L + r) r ≤ 0 * Nat.choose (L + D + r) r) : h ≤ 0 :=
  dilworth_numeric h 0 r D H

end DualGenericBound

-- Scope: the principal exact numerical lemma `∀ L, h*C(L+r,r) ≤ d*C(L+D+r,r) → h ≤ d`.
#print axioms DualGenericBound.dilworth_numeric
-- Scope: the explicit finite certificate `L = d*D*r*2^D + r` (and beyond) when `d < h`.
#print axioms DualGenericBound.certificate
