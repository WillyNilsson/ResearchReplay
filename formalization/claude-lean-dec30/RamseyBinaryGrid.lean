import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RamseyBinaryGrid

/-- The parity polynomials `P_ε(x,y) = A_ε + B_ε x + C_ε y + D_ε (x² - y²)`, `ε : Bool`
(`false` = even parity, `true` = odd parity). -/
def P (A B C D : Bool → ℝ) (e : Bool) (x y : ℝ) : ℝ :=
  A e + B e * x + C e * y + D e * (x ^ 2 - y ^ 2)

/-- The grid array `w_{ij} = P_ε(i,j)` with `ε = (i+j) mod 2`. -/
def w (A B C D : Bool → ℝ) (i j : ℤ) : ℝ :=
  if (i + j) % 2 = 0 then P A B C D false (i : ℝ) (j : ℝ) else P A B C D true (i : ℝ) (j : ℝ)

/-- Second difference of a grid array at center `(i,j)` in direction `(di,dj)`. -/
def sd (f : ℤ → ℤ → ℝ) (i j di dj : ℤ) : ℝ :=
  f (i + di) (j + dj) - 2 * f i j + f (i - di) (j - dj)

/-- Reusable three-point interpolation: a polynomial of degree ≤ 2 vanishing at three
distinct points is identically zero. -/
lemma interp3 {a b c x₁ x₂ x₃ : ℝ} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (h1 : a + b * x₁ + c * x₁ ^ 2 = 0) (h2 : a + b * x₂ + c * x₂ ^ 2 = 0)
    (h3 : a + b * x₃ + c * x₃ ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e1 : (x₂ - x₁) * (b + c * (x₁ + x₂)) = 0 := by linear_combination h2 - h1
  have f1 : b + c * (x₁ + x₂) = 0 :=
    (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr (Ne.symm h12))
  have e2 : (x₃ - x₁) * (b + c * (x₁ + x₃)) = 0 := by linear_combination h3 - h1
  have f2 : b + c * (x₁ + x₃) = 0 :=
    (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr (Ne.symm h13))
  have e3 : (x₃ - x₂) * c = 0 := by linear_combination f2 - f1
  have hc : c = 0 := (mul_eq_zero.mp e3).resolve_left (sub_ne_zero.mpr (Ne.symm h23))
  have hb : b = 0 := by rw [hc] at f1; linarith
  have ha : a = 0 := by rw [hb, hc] at h1; linarith
  exact ⟨ha, hb, hc⟩

/-- A polynomial `α + β x + γ y + δ (x² - y²)` vanishing on a 3×3 product grid is zero. -/
lemma grid3 {α β γ δ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)
    (h : ∀ x y : ℝ, (x = x₁ ∨ x = x₂ ∨ x = x₃) → (y = y₁ ∨ y = y₂ ∨ y = y₃) →
      α + β * x + γ * y + δ * (x ^ 2 - y ^ 2) = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  have row : ∀ y, (y = y₁ ∨ y = y₂ ∨ y = y₃) →
      (α + γ * y - δ * y ^ 2 = 0 ∧ β = 0 ∧ δ = 0) := by
    intro y hy
    exact interp3 hx12 hx13 hx23
      (by linear_combination h x₁ y (Or.inl rfl) hy)
      (by linear_combination h x₂ y (Or.inr (Or.inl rfl)) hy)
      (by linear_combination h x₃ y (Or.inr (Or.inr rfl)) hy)
  obtain ⟨r1, hβ, hδ⟩ := row y₁ (Or.inl rfl)
  obtain ⟨r2, -, -⟩ := row y₂ (Or.inr (Or.inl rfl))
  obtain ⟨r3, -, -⟩ := row y₃ (Or.inr (Or.inr rfl))
  have := interp3 (a := α) (b := γ) (c := -δ) hy12 hy13 hy23
    (by linear_combination r1) (by linear_combination r2) (by linear_combination r3)
  exact ⟨this.1, hβ, this.2.1, hδ⟩

/-- Derivation of the displayed constraint from the (2,1) second difference, even centers. -/
lemma sd_even (A B C D : Bool → ℝ) (i j : ℤ) (h : (i + j) % 2 = 0) :
    sd (w A B C D) i j 2 1
      = 2 * (P A B C D true i j - P A B C D false i j) + 6 * D true := by
  have h1 : (i + 2 + (j + 1)) % 2 ≠ 0 := by omega
  have h2 : (i - 2 + (j - 1)) % 2 ≠ 0 := by omega
  simp only [sd, w, if_pos h, if_neg h1, if_neg h2, P]
  push_cast
  ring

/-- Derivation of the displayed constraint from the (2,1) second difference, odd centers. -/
lemma sd_odd (A B C D : Bool → ℝ) (i j : ℤ) (h : (i + j) % 2 ≠ 0) :
    sd (w A B C D) i j 2 1
      = 2 * (P A B C D false i j - P A B C D true i j) + 6 * D false := by
  have h1 : (i + 2 + (j + 1)) % 2 = 0 := by omega
  have h2 : (i - 2 + (j - 1)) % 2 = 0 := by omega
  simp only [sd, w, if_neg h, if_pos h1, if_pos h2, P]
  push_cast
  ring

lemma even_eq (A B C D : Bool → ℝ)
    (hev : ∀ i ∈ ({2, 4, 6} : Finset ℤ), ∀ j ∈ ({2, 4, 6} : Finset ℤ),
      sd (w A B C D) i j 2 1 = 0) :
    ∀ i j : ℤ, i ∈ ({2, 4, 6} : Finset ℤ) → j ∈ ({2, 4, 6} : Finset ℤ) →
      (2 * (A true - A false) + 6 * D true) + 2 * (B true - B false) * (i : ℝ)
        + 2 * (C true - C false) * (j : ℝ)
        + 2 * (D true - D false) * ((i : ℝ) ^ 2 - (j : ℝ) ^ 2) = 0 := by
  intro i j hi hj
  have hp : (i + j) % 2 = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega
  have h0 := hev i hi j hj
  rw [sd_even A B C D i j hp] at h0
  unfold P at h0
  linear_combination h0

lemma odd_eq (A B C D : Bool → ℝ)
    (hod : ∀ i ∈ ({2, 4, 6} : Finset ℤ), ∀ j ∈ ({1, 3, 5} : Finset ℤ),
      sd (w A B C D) i j 2 1 = 0) :
    ∀ i j : ℤ, i ∈ ({2, 4, 6} : Finset ℤ) → j ∈ ({1, 3, 5} : Finset ℤ) →
      (2 * (A false - A true) + 6 * D false) + 2 * (B false - B true) * (i : ℝ)
        + 2 * (C false - C true) * (j : ℝ)
        + 2 * (D false - D true) * ((i : ℝ) ^ 2 - (j : ℝ) ^ 2) = 0 := by
  intro i j hi hj
  have hp : (i + j) % 2 ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega
  have h0 := hod i hi j hj
  rw [sd_odd A B C D i j hp] at h0
  unfold P at h0
  linear_combination h0

/-- Scope: parity obstruction. If the parity-wise array `w_{ij} = P_{(i+j) mod 2}(i,j)` has
vanishing (2,1) second differences at the centers `i ∈ {2,4,6}`, `j ∈ {2,4,6}` (even) and
`i ∈ {2,4,6}`, `j ∈ {1,3,5}` (odd), then `D₀ = D₁ = 0` and `P₀ = P₁` on all of `ℝ²`. -/
theorem parity_obstruction (A B C D : Bool → ℝ)
    (hev : ∀ i ∈ ({2, 4, 6} : Finset ℤ), ∀ j ∈ ({2, 4, 6} : Finset ℤ),
      sd (w A B C D) i j 2 1 = 0)
    (hod : ∀ i ∈ ({2, 4, 6} : Finset ℤ), ∀ j ∈ ({1, 3, 5} : Finset ℤ),
      sd (w A B C D) i j 2 1 = 0) :
    D false = 0 ∧ D true = 0 ∧ ∀ x y : ℝ, P A B C D false x y = P A B C D true x y := by
  have hE := even_eq A B C D hev
  have hO := odd_eq A B C D hod
  obtain ⟨e1, e2, e3, e4⟩ := grid3
    (α := 2 * (A true - A false) + 6 * D true) (β := 2 * (B true - B false))
    (γ := 2 * (C true - C false)) (δ := 2 * (D true - D false))
    (x₁ := ((2 : ℤ) : ℝ)) (x₂ := ((4 : ℤ) : ℝ)) (x₃ := ((6 : ℤ) : ℝ))
    (y₁ := ((2 : ℤ) : ℝ)) (y₂ := ((4 : ℤ) : ℝ)) (y₃ := ((6 : ℤ) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro x y hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        exact hE _ _ (by simp) (by simp))
  obtain ⟨o1, -, -, -⟩ := grid3
    (α := 2 * (A false - A true) + 6 * D false) (β := 2 * (B false - B true))
    (γ := 2 * (C false - C true)) (δ := 2 * (D false - D true))
    (x₁ := ((2 : ℤ) : ℝ)) (x₂ := ((4 : ℤ) : ℝ)) (x₃ := ((6 : ℤ) : ℝ))
    (y₁ := ((1 : ℤ) : ℝ)) (y₂ := ((3 : ℤ) : ℝ)) (y₃ := ((5 : ℤ) : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro x y hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        exact hO _ _ (by simp) (by simp))
  have hD : D true = D false := by linarith
  have hD0 : D false = 0 := by linarith
  have hD1 : D true = 0 := by linarith
  have hA : A false = A true := by linarith
  refine ⟨hD0, hD1, fun x y => ?_⟩
  unfold P
  linear_combination hA - (x / 2) * e2 - (y / 2) * e3 - ((x ^ 2 - y ^ 2) / 2) * e4

end RamseyBinaryGrid

#print axioms RamseyBinaryGrid.parity_obstruction
