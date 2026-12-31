import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The dyadic example of the five conic equations (over `F₂ = ZMod 2`)

All Hilbert-pairing data are encoded over `ZMod 2`. A vector in `G^∨ = F₂^4`
with code `n` (basis `1,2,4,8`) is written as its bit vector. The five pairs are

* `(u₁,v₁) = (1,2)`
* `(u₂,v₂) = (4,8)`
* `(u₃,v₃) = (5,15)`
* `(u₄,v₄) = (9,7)`
* `(u₅,v₅) = (13,6)`.

A Gram matrix `S` satisfies the five conic equations when `uᵢᵀ S vᵢ = 0` for all `i`.
-/

namespace FivefoldDyadic

abbrev V3 := Fin 3 → ZMod 2
abbrev V4 := Fin 4 → ZMod 2
abbrev Mat4 := Fin 4 → Fin 4 → ZMod 2

/-- Bit vectors of the codes `1,4,5,9,13`. -/
def uVec : Fin 5 → V4 :=
  ![![1,0,0,0], ![0,0,1,0], ![1,0,1,0], ![1,0,0,1], ![1,0,1,1]]

/-- Bit vectors of the codes `2,8,15,7,6`. -/
def vVec : Fin 5 → V4 :=
  ![![0,1,0,0], ![0,0,0,1], ![1,1,1,1], ![1,1,1,0], ![0,1,1,0]]

/-- The bilinear expression `xᵀ S y`. -/
def bil (S : Mat4) (x y : V4) : ZMod 2 :=
  x 0 * (S 0 0 * y 0 + S 0 1 * y 1 + S 0 2 * y 2 + S 0 3 * y 3) +
  x 1 * (S 1 0 * y 0 + S 1 1 * y 1 + S 1 2 * y 2 + S 1 3 * y 3) +
  x 2 * (S 2 0 * y 0 + S 2 1 * y 1 + S 2 2 * y 2 + S 2 3 * y 3) +
  x 3 * (S 3 0 * y 0 + S 3 1 * y 1 + S 3 2 * y 2 + S 3 3 * y 3)

/-- Gram matrix of an ordered four-tuple with respect to a pairing `B`. -/
def gram {V : Type} (B : V → V → ZMod 2) (t : Fin 4 → V) : Mat4 :=
  fun i j => B (t i) (t j)

/-! ## 1. The exact Gram matrix: norm-one line ⊥ symplectic plane -/

/-- Pairing on `F₂^3`:
* `e₁` spans a norm-one line;
* `⟨e₂,e₃⟩` is a symplectic plane perpendicular to it. -/
def dyB (x y : V3) : ZMod 2 := x 0 * y 0 + x 1 * y 2 + x 2 * y 1

def e₁ : V3 := ![1,0,0]
def e₂ : V3 := ![0,1,0]
def e₃ : V3 := ![0,0,1]

theorem dyB_symm (x y : V3) : dyB x y = dyB y x := by
  unfold dyB; ring

theorem dyB_basis :
    dyB e₁ e₁ = 1 ∧ dyB e₁ e₂ = 0 ∧ dyB e₁ e₃ = 0 ∧
    dyB e₂ e₂ = 0 ∧ dyB e₃ e₃ = 0 ∧ dyB e₂ e₃ = 1 := by
  decide

/-- The ordered tuple `(e₁,e₂,e₃,e₃)`. -/
def dyTuple : Fin 4 → V3 := ![e₁, e₂, e₃, e₃]

def Sdy : Mat4 := ![![1,0,0,0], ![0,0,1,1], ![0,1,0,0], ![0,1,0,0]]

theorem gram_dyTuple : gram dyB dyTuple = Sdy := by
  funext i j
  revert i j
  decide

/-- Scope: dyadic example.
For the exact Gram matrix (norm-one line ⊥ symplectic plane), the tuple
`(e₁,e₂,e₃,e₃)` has `S₂₄ = 1` and satisfies all five conic equations. -/
theorem dyadic_example :
    gram dyB dyTuple 1 3 = 1 ∧
      ∀ i : Fin 5, bil (gram dyB dyTuple) (uVec i) (vVec i) = 0 := by
  rw [gram_dyTuple]
  decide

/-! ## 2. Inside an orthogonal triple of norm-one vectors -/

/-- Standard dot product on `F₂^3`.
The standard basis `e₁,e₂,e₃` is an orthogonal triple of norm-one vectors. -/
def dotB (x y : V3) : ZMod 2 := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

theorem dotB_basis :
    dotB e₁ e₁ = 1 ∧ dotB e₂ e₂ = 1 ∧ dotB e₃ e₃ = 1 ∧
    dotB e₁ e₂ = 0 ∧ dotB e₁ e₃ = 0 ∧ dotB e₂ e₃ = 0 := by
  decide

/-- `g₁ = f₁+f₂+f₃` is the sum of the three norm-one vectors. -/
def g₁ : V3 := ![1,1,1]
/-- `g₂ = f₁+f₂` lies in the plane orthogonal to `g₁`. -/
def g₂ : V3 := ![1,1,0]
/-- `g₃ = f₂+f₃` lies in the plane orthogonal to `g₁`. -/
def g₃ : V3 := ![0,1,1]

/-- Change of basis `x ↦ x₀ g₁ + x₁ g₂ + x₂ g₃`. -/
def phi (x : V3) : V3 := ![x 0 + x 1, x 0 + x 1 + x 2, x 0 + x 2]

/-- Its inverse. -/
def psi (y : V3) : V3 := ![y 0 + y 1 + y 2, y 1 + y 2, y 0 + y 1]

theorem phi0 (x : V3) : phi x 0 = x 0 + x 1 := rfl
theorem phi1 (x : V3) : phi x 1 = x 0 + x 1 + x 2 := rfl
theorem phi2 (x : V3) : phi x 2 = x 0 + x 2 := rfl
theorem psi0 (y : V3) : psi y 0 = y 0 + y 1 + y 2 := rfl
theorem psi1 (y : V3) : psi y 1 = y 1 + y 2 := rfl
theorem psi2 (y : V3) : psi y 2 = y 0 + y 1 := rfl

theorem two_eq_zero : (2 : ZMod 2) = 0 := by decide

theorem ext3 {x y : V3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem phi_basis : phi e₁ = g₁ ∧ phi e₂ = g₂ ∧ phi e₃ = g₃ := by
  decide

theorem psi_phi (x : V3) : psi (phi x) = x := by
  have h2 := two_eq_zero
  refine ext3 ?_ ?_ ?_
  · simp only [psi0, phi0, phi1, phi2]
    linear_combination (x 0 + x 1 + x 2) * h2
  · simp only [psi1, phi0, phi1, phi2]
    linear_combination (x 0 + x 2) * h2
  · simp only [psi2, phi0, phi1, phi2]
    linear_combination (x 0 + x 1) * h2

theorem phi_psi (y : V3) : phi (psi y) = y := by
  have h2 := two_eq_zero
  refine ext3 ?_ ?_ ?_
  · simp only [phi0, psi0, psi1, psi2]
    linear_combination (y 1 + y 2) * h2
  · simp only [phi1, psi0, psi1, psi2]
    linear_combination (y 0 + y 1 + y 2) * h2
  · simp only [phi2, psi0, psi1, psi2]
    linear_combination (y 0 + y 1) * h2

/-- The change of basis carries the exact Gram form onto the dot product. -/
theorem dotB_phi (x y : V3) : dotB (phi x) (phi y) = dyB x y := by
  have h2 := two_eq_zero
  simp only [dotB, dyB, phi0, phi1, phi2]
  linear_combination
    (x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + x 1 * y 1 +
      x 0 * y 2 + x 2 * y 0 + x 2 * y 2) * h2

/-- The tuple `(g₁,g₂,g₃,g₃)` inside the orthogonal triple. -/
def orthTuple : Fin 4 → V3 := ![g₁, g₂, g₃, g₃]

theorem gram_orthTuple : gram dotB orthTuple = gram dyB dyTuple := by
  have hφ : ∀ i, orthTuple i = phi (dyTuple i) := by decide
  funext i j
  simp only [gram, hφ, dotB_phi]

/-- Scope: orthogonal triple over `F₂`.
* `g₁ = f₁+f₂+f₃` is norm one.
* `⟨g₂,g₃⟩` is a symplectic plane perpendicular to `g₁`.
* `phi` is an invertible change of basis.
* The tuple `(g₁,g₂,g₃,g₃)` has `S₂₄ = 1` and satisfies the five conic equations. -/
theorem orth_triple_example :
    (dotB g₁ g₁ = 1 ∧ dotB g₁ g₂ = 0 ∧ dotB g₁ g₃ = 0 ∧
      dotB g₂ g₂ = 0 ∧ dotB g₃ g₃ = 0 ∧ dotB g₂ g₃ = 1) ∧
    (∀ x, psi (phi x) = x) ∧ (∀ y, phi (psi y) = y) ∧
    (∀ x y, dotB (phi x) (phi y) = dyB x y) ∧
    gram dotB orthTuple 1 3 = 1 ∧
      ∀ i : Fin 5, bil (gram dotB orthTuple) (uVec i) (vVec i) = 0 := by
  refine ⟨by decide, psi_phi, phi_psi, dotB_phi, ?_⟩
  rw [gram_orthTuple]
  exact dyadic_example

/-! ## 3. The four choices in the alternating plane `W^⊥` -/

/-- Standard symplectic form on `F₂^4`. -/
def omega (x y : V4) : ZMod 2 := x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2

theorem omega_alt (x : V4) : omega x x = 0 := by
  have h2 := two_eq_zero
  unfold omega
  linear_combination (x 0 * x 1 + x 2 * x 3) * h2

theorem omega_symm (x y : V4) : omega x y = omega y x := by
  unfold omega; ring

theorem omega_nondeg (x : V4) (h : ∀ y, omega x y = 0) : x = 0 := by
  have a0 := h ![0,1,0,0]
  have a1 := h ![1,0,0,0]
  have a2 := h ![0,0,0,1]
  have a3 := h ![0,0,1,0]
  have e0 : omega x ![0,1,0,0] = x 0 * 1 + x 1 * 0 + x 2 * 0 + x 3 * 0 := rfl
  have e1 : omega x ![1,0,0,0] = x 0 * 0 + x 1 * 1 + x 2 * 0 + x 3 * 0 := rfl
  have e2 : omega x ![0,0,0,1] = x 0 * 0 + x 1 * 0 + x 2 * 1 + x 3 * 0 := rfl
  have e3 : omega x ![0,0,1,0] = x 0 * 0 + x 1 * 0 + x 2 * 0 + x 3 * 1 := rfl
  rw [e0] at a0
  rw [e1] at a1
  rw [e2] at a2
  rw [e3] at a3
  simp only [mul_one, mul_zero, add_zero, zero_add] at a0 a1 a2 a3
  funext i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

/-- The alternating matrix with `S₁₃ = a` and `S₂₄ = b` in `W^⊥`. -/
def altS (a b : ZMod 2) : Mat4 :=
  ![![0, 0, a, a + b], ![0, 0, a + b, b], ![a, a + b, 0, 0], ![a + b, b, 0, 0]]

/-- A general alternating `4×4` matrix over `F₂`. -/
def altGen (x12 x13 x14 x23 x24 x34 : ZMod 2) : Mat4 :=
  ![![0, x12, x13, x14], ![x12, 0, x23, x24], ![x13, x23, 0, x34], ![x14, x24, x34, 0]]

/-- The alternating solutions are exactly the matrices `altS a b`. -/
theorem alt_solutions :
    ∀ x12 x13 x14 x23 x24 x34 : ZMod 2,
      (∀ i : Fin 5, bil (altGen x12 x13 x14 x23 x24 x34) (uVec i) (vVec i) = 0) ↔
        altGen x12 x13 x14 x23 x24 x34 = altS x13 x24 := by
  decide

theorem altS_injective :
    ∀ a b a' b' : ZMod 2, altS a b = altS a' b' → a = a' ∧ b = b' := by
  decide

def T00 : Fin 4 → V4 := ![![0,0,0,0], ![0,0,0,0], ![0,0,0,0], ![0,0,0,0]]
def T10 : Fin 4 → V4 := ![![1,0,0,0], ![1,0,0,1], ![0,1,0,0], ![0,1,1,0]]
def T01 : Fin 4 → V4 := ![![1,0,0,1], ![1,0,0,0], ![0,1,1,0], ![0,1,0,0]]
def T11 : Fin 4 → V4 := ![![1,0,0,0], ![0,0,1,0], ![0,1,0,0], ![0,0,0,1]]

/-- Explicit realizing tuple in the symplectic space `(F₂^4, ω)` for each choice. -/
def realT (a b : ZMod 2) : Fin 4 → V4 :=
  if a = 0 then (if b = 0 then T00 else T01) else (if b = 0 then T10 else T11)

theorem realize : ∀ a b : ZMod 2, gram omega (realT a b) = altS a b := by
  decide

/-- Scope: alternating plane `W^⊥`.
* The alternating solutions of the five conic equations are exactly the four
  distinct matrices `altS a b`, parametrized by `(S₁₃,S₂₄)`.
* Each of the four occurs as the Gram matrix of an explicit tuple in the
  nondegenerate symplectic space `(F₂^4, ω)`. -/
theorem four_alternating_choices :
    (∀ x, omega x x = 0) ∧ (∀ x, (∀ y, omega x y = 0) → x = 0) ∧
    (∀ x12 x13 x14 x23 x24 x34 : ZMod 2,
      (∀ i : Fin 5, bil (altGen x12 x13 x14 x23 x24 x34) (uVec i) (vVec i) = 0) ↔
        altGen x12 x13 x14 x23 x24 x34 = altS x13 x24) ∧
    (∀ a b a' b' : ZMod 2, altS a b = altS a' b' → a = a' ∧ b = b') ∧
    (∀ a b : ZMod 2, ∃ t : Fin 4 → V4, gram omega t = altS a b ∧
      ∀ i : Fin 5, bil (gram omega t) (uVec i) (vVec i) = 0) := by
  refine ⟨omega_alt, omega_nondeg, alt_solutions, altS_injective, ?_⟩
  intro a b
  refine ⟨realT a b, realize a b, ?_⟩
  rw [realize a b]
  have key : ∀ a b : ZMod 2, ∀ i : Fin 5, bil (altS a b) (uVec i) (vVec i) = 0 := by
    decide
  exact key a b

end FivefoldDyadic

#print axioms FivefoldDyadic.dyadic_example
#print axioms FivefoldDyadic.orth_triple_example
#print axioms FivefoldDyadic.four_alternating_choices
