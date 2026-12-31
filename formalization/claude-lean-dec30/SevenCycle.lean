import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SevenCycle: the cyclic integer rigidity argument of §5

Setting.
* There are three edges i = 1, 2, 3. Each edge carries one base list `Aᵢ` of
  common length `m`, modelled as a weakly increasing map `Fin m → ℝ`.
  This encodes the cyclic equality `Uᵢ = L_{i+1}`.
* Values live in `WithBot (WithTop ℝ)`, so that `−∞ = ⊥` and `+∞ = ↑⊤`.
* `upperPad A j` is the upper list `Û`: entry `A j` for `j < m`, and `+∞` for
  `j ≥ m`. These are the appended copies of `+∞`.
* `lowerPad A d j` is the lower list `L̂`: `−∞` for `j < d`, which are the `d`
  prepended copies, and then `A (j - d)`. The truncated subtraction `j - d` is
  only used under the guard `¬ j < d`. Indices `j ≥ m + d` lie outside the
  padded list and are never used, because every index `k_j` satisfies
  `k_j < m + d_j`.
* Comparison (4) on edge i is `L̂_{i+1}[k_{i+1}] < Û_i[k_i]`.
-/

namespace SevenCycle

/-- Extended reals with distinct `−∞ = ⊥` and `+∞ = ↑⊤`. -/
abbrev XR := WithBot (WithTop ℝ)

/-- A finite value. -/
def fv (x : ℝ) : XR := ((x : WithTop ℝ) : WithBot (WithTop ℝ))

/-- `+∞`. -/
def posInf : XR := ((⊤ : WithTop ℝ) : WithBot (WithTop ℝ))

/-- `−∞`. -/
def negInf : XR := ⊥

/-- Upper list padded at the end with `+∞`. -/
def upperPad {m : ℕ} (A : Fin m → ℝ) (j : ℕ) : XR :=
  if h : j < m then fv (A ⟨j, h⟩) else posInf

/-- Lower list padded at the front with `d` copies of `−∞`. -/
def lowerPad {m : ℕ} (A : Fin m → ℝ) (d j : ℕ) : XR :=
  if j < d then negInf else if h : j - d < m then fv (A ⟨j - d, h⟩) else posInf

lemma fv_lt {a b : ℝ} : fv a < fv b ↔ a < b := by
  unfold fv
  exact WithBot.coe_lt_coe.trans WithTop.coe_lt_coe

/-- One edge. The comparison forces `k' ≤ k + d' - 1`, written without
subtraction as `k' + 1 ≤ k + d'`. -/
lemma edge {m : ℕ} {A : Fin m → ℝ} (hA : Monotone A) {d' k k' : ℕ}
    (hk' : k' < m + d') (h : lowerPad A d' k' < upperPad A k) :
    k' + 1 ≤ k + d' := by
  by_cases h1 : k' < d'
  · omega
  by_cases h2 : k < m
  · have h3 : k' - d' < m := by omega
    have hl : lowerPad A d' k' = fv (A ⟨k' - d', h3⟩) := by
      unfold lowerPad; rw [if_neg h1, dif_pos h3]
    have hu : upperPad A k = fv (A ⟨k, h2⟩) := by
      unfold upperPad; rw [dif_pos h2]
    rw [hl, hu, fv_lt] at h
    by_contra hc
    have hle : (⟨k, h2⟩ : Fin m) ≤ ⟨k' - d', h3⟩ := Fin.mk_le_mk.mpr (by omega)
    have := hA hle
    linarith
  · omega

/-- At an internal cut, equality in the edge inequality forces a strict
increase. -/
lemma cut {m : ℕ} (A : Fin m → ℝ) {d k k' : ℕ} (heq : k' + 1 = k + d)
    (h1 : 1 ≤ k) (hkm : k < m) (h : lowerPad A d k' < upperPad A k) :
    A ⟨k - 1, by omega⟩ < A ⟨k, hkm⟩ := by
  have n1 : ¬ k' < d := by omega
  have h2 : k' - d < m := by omega
  have hfin : (⟨k' - d, h2⟩ : Fin m) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by show k' - d = k - 1; omega)
  have hl : lowerPad A d k' = fv (A ⟨k - 1, by omega⟩) := by
    unfold lowerPad; rw [if_neg n1, dif_pos h2, hfin]
  have hu : upperPad A k = fv (A ⟨k, hkm⟩) := by
    unfold upperPad; rw [dif_pos hkm]
  rw [hl, hu, fv_lt] at h
  exact h

/- Scope: the full §5 rigidity argument, for an arbitrary common length `m`,
arbitrary weakly increasing base lists `A₁, A₂, A₃` (with `Aᵢ = Uᵢ = L_{i+1}`),
and arbitrary `d₁ + d₂ + d₃ = 3`. Assume the index bounds `0 ≤ kᵢ < m + dᵢ`
and the three strict comparisons (4), `L̂_{i+1}[k_{i+1}] < Û_i[k_i]`. Then:
* every cyclic inequality is an equality, `k_{i+1} + 1 = k_i + d_{i+1}`;
* `k_i ≤ m`;
* at each internal cut `1 ≤ k_i < m`, we have `Aᵢ[k_i - 1] < Aᵢ[k_i]`. -/
theorem rigidity {m : ℕ} (A₁ A₂ A₃ : Fin m → ℝ)
    (hA₁ : Monotone A₁) (hA₂ : Monotone A₂) (hA₃ : Monotone A₃)
    (d₁ d₂ d₃ k₁ k₂ k₃ : ℕ) (hd : d₁ + d₂ + d₃ = 3)
    (hk₁ : k₁ < m + d₁) (hk₂ : k₂ < m + d₂) (hk₃ : k₃ < m + d₃)
    (c₁ : lowerPad A₁ d₂ k₂ < upperPad A₁ k₁)
    (c₂ : lowerPad A₂ d₃ k₃ < upperPad A₂ k₂)
    (c₃ : lowerPad A₃ d₁ k₁ < upperPad A₃ k₃) :
    (k₂ + 1 = k₁ + d₂ ∧ k₃ + 1 = k₂ + d₃ ∧ k₁ + 1 = k₃ + d₁) ∧
    (k₁ ≤ m ∧ k₂ ≤ m ∧ k₃ ≤ m) ∧
    (∀ (h1 : 1 ≤ k₁) (h2 : k₁ < m), A₁ ⟨k₁ - 1, by omega⟩ < A₁ ⟨k₁, h2⟩) ∧
    (∀ (h1 : 1 ≤ k₂) (h2 : k₂ < m), A₂ ⟨k₂ - 1, by omega⟩ < A₂ ⟨k₂, h2⟩) ∧
    (∀ (h1 : 1 ≤ k₃) (h2 : k₃ < m), A₃ ⟨k₃ - 1, by omega⟩ < A₃ ⟨k₃, h2⟩) := by
  have e1 := edge hA₁ hk₂ c₁
  have e2 := edge hA₂ hk₃ c₂
  have e3 := edge hA₃ hk₁ c₃
  have q1 : k₂ + 1 = k₁ + d₂ := by omega
  have q2 : k₃ + 1 = k₂ + d₃ := by omega
  have q3 : k₁ + 1 = k₃ + d₁ := by omega
  refine ⟨⟨q1, q2, q3⟩, ⟨by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
  · exact fun h1 h2 => cut A₁ q1 h1 h2 c₁
  · exact fun h1 h2 => cut A₂ q2 h1 h2 c₂
  · exact fun h1 h2 => cut A₃ q3 h1 h2 c₃

end SevenCycle

#print axioms SevenCycle.rigidity
