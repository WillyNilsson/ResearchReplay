import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MQBalance: change of measure for penalized paths (finite state space)

States form a finite type `ι`.

* Total holding rate: `Λ i = ∑ j, b i j`. Because `b i i = 0` is assumed,
  this is the paper's `∑_{j ≠ i} b i j`.
* The resolvent equation is
  `(1 + Λ i) g i - ∑ j, b i j w i j g j = v i`. By the same remark, this is
  the paper's sum over `j ≠ i`.
* The mass of the list `(i₀, i₁, …, i_k)` is
  `π i₀ / (1 + Λ i_k) * ∏_{ℓ} b_{i_{ℓ-1} i_ℓ} / (1 + Λ i_{ℓ-1})`.
  It is defined recursively from a start state and the list of subsequent
  states.

The existence of a positive solution `g` of the resolvent equation is not
proved here. It is taken as a hypothesis. No edge rate `b i j` is assumed
nonzero, and we never divide by edge rates.
-/

namespace MQBalance

noncomputable section

open Finset

variable {ι : Type*} [Fintype ι]

/-- Total holding rate `Λ i = ∑ j, b i j`. -/
def hold (b : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, b i j

/-- The tail part of the mass of the path that starts at `i` and then visits `l`. -/
def tailMass (b : ι → ι → ℝ) : ι → List ι → ℝ
  | i, [] => 1 / (1 + hold b i)
  | i, j :: l => b i j / (1 + hold b i) * tailMass b j l

/-- The mass of the path `i, l₁, …, l_k` under masses `π` and rates `b`. -/
def mass (π : ι → ℝ) (b : ι → ι → ℝ) (i : ι) (l : List ι) : ℝ :=
  π i * tailMass b i l

/-- The product of the penalties along the path. -/
def pen (w : ι → ι → ℝ) : ι → List ι → ℝ
  | _, [] => 1
  | i, j :: l => w i j * pen w j l

/-- The last state of the path. -/
def lastState : ι → List ι → ι
  | i, [] => i
  | _, j :: l => lastState j l

/-- New stationary masses `m i = π i v i g i`. -/
def newMass (π v g : ι → ℝ) (i : ι) : ℝ := π i * v i * g i

/-- New rates `b' i j = b i j w i j g j / v i`. -/
def newRate (b w : ι → ι → ℝ) (g v : ι → ℝ) (i j : ι) : ℝ :=
  b i j * w i j * g j / v i

theorem one_add_hold_pos (b : ι → ι → ℝ) (hb : ∀ i j, 0 ≤ b i j) (i : ι) :
    0 < 1 + hold b i := by
  have : 0 ≤ hold b i := Finset.sum_nonneg (fun j _ => hb i j)
  linarith

-- Scope: the new total holding formula `1 + Λ'_i = (1 + Λ_i) g_i / v_i`.
theorem hold_new (b w : ι → ι → ℝ) (g v : ι → ℝ)
    (hv : ∀ i, 0 < v i)
    (hres : ∀ i, (1 + hold b i) * g i - ∑ j, b i j * w i j * g j = v i)
    (i : ι) :
    1 + hold (newRate b w g v) i = (1 + hold b i) * g i / v i := by
  have hvi := (hv i).ne'
  have h := hres i
  have hs : hold (newRate b w g v) i = (∑ j, b i j * w i j * g j) / v i := by
    unfold hold newRate
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
  rw [hs, eq_div_iff hvi, add_mul, div_mul_cancel₀ _ hvi]
  linarith

omit [Fintype ι] in
-- Scope: the new rates again vanish on the diagonal.
theorem newRate_diag (b w : ι → ι → ℝ) (g v : ι → ℝ)
    (hdiag : ∀ i, b i i = 0) (i : ι) : newRate b w g v i i = 0 := by
  unfold newRate
  rw [hdiag i]
  ring

omit [Fintype ι] in
-- Scope: detailed balance `m_i b'_{ij} = m_j b'_{ji}`.
theorem detailed_balance (π : ι → ℝ) (b w : ι → ι → ℝ) (g v : ι → ℝ)
    (hrev : ∀ i j, π i * b i j = π j * b j i)
    (hw : ∀ i j, w i j = w j i)
    (hv : ∀ i, 0 < v i) (i j : ι) :
    newMass π v g i * newRate b w g v i j
      = newMass π v g j * newRate b w g v j i := by
  have key : ∀ a c : ι, newMass π v g a * newRate b w g v a c
      = π a * b a c * w a c * g a * g c := by
    intro a c
    have h1 : v a * (v a)⁻¹ = 1 := mul_inv_cancel₀ (hv a).ne'
    unfold newMass newRate
    rw [div_eq_mul_inv]
    linear_combination (π a * g a * b a c * w a c * g c) * h1
  rw [key i j, key j i, hrev i j, hw i j]
  ring

-- Scope: telescoping of the tail part, by induction on the list with an arbitrary start.
theorem tail_new (b w : ι → ι → ℝ) (g v : ι → ℝ)
    (hb : ∀ i j, 0 ≤ b i j)
    (hg : ∀ i, 0 < g i) (hv : ∀ i, 0 < v i)
    (hres : ∀ i, (1 + hold b i) * g i - ∑ j, b i j * w i j * g j = v i)
    (l : List ι) : ∀ i : ι,
    tailMass (newRate b w g v) i l
      = tailMass b i l * v (lastState i l) * pen w i l / g i := by
  induction l with
  | nil =>
    intro i
    have hH := (one_add_hold_pos b hb i).ne'
    have hgi := (hg i).ne'
    have hvi := (hv i).ne'
    simp only [tailMass, lastState, pen]
    rw [hold_new b w g v hv hres i]
    field_simp
    try ring
  | cons j l ih =>
    intro i
    have hH := (one_add_hold_pos b hb i).ne'
    have hgi := (hg i).ne'
    have hgj := (hg j).ne'
    have hvi := (hv i).ne'
    simp only [tailMass, lastState, pen]
    rw [ih j, hold_new b w g v hv hres i]
    unfold newRate
    field_simp
    try ring

-- Scope: main factorization. The new mass of every finite path equals the old mass
-- times `v(i₀) v(i_k)` times the product of the penalties along the path.
theorem mass_new (π : ι → ℝ) (b w : ι → ι → ℝ) (g v : ι → ℝ)
    (hb : ∀ i j, 0 ≤ b i j)
    (hg : ∀ i, 0 < g i) (hv : ∀ i, 0 < v i)
    (hres : ∀ i, (1 + hold b i) * g i - ∑ j, b i j * w i j * g j = v i)
    (i : ι) (l : List ι) :
    mass (newMass π v g) (newRate b w g v) i l
      = mass π b i l * v i * v (lastState i l) * pen w i l := by
  unfold mass newMass
  rw [tail_new b w g v hb hg hv hres l i]
  have h1 : g i * (g i)⁻¹ = 1 := mul_inv_cancel₀ (hg i).ne'
  rw [div_eq_mul_inv]
  linear_combination
    (π i * v i * tailMass b i l * v (lastState i l) * pen w i l) * h1

end

end MQBalance

#print axioms MQBalance.hold_new
#print axioms MQBalance.detailed_balance
#print axioms MQBalance.mass_new
