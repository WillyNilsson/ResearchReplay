import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# OrbitRay: odd-lattice estimates in doubled coordinates

A numerical class `xA + yB` is recorded by its doubled coordinates `(x, Y)`, where `Y = 2y`.
Integrality is the condition `x ≡ Y (mod 2)`.

* `K = (2,4)`, `B = (0,2)`, `A = (1,0)`, `Q₁ = (1,1)` and `Q₂ = (1,-1)`.
* The negative curve is `C = (r,-1)` with `r` a positive odd integer.
* Since `A² = B² = 0` and `A·B = 1`, twice the intersection number is
  `dint x Y x' Y' = x*Y' + x'*Y`.

Geometric inputs are not formalized here. These include Riemann–Roch, Serre duality,
Kawamata–Viehweg vanishing, exceptionality and the existence and uniqueness of `C`.
In particular, the inequality `u ≤ r` is taken as a hypothesis in `H_link`.
The paper derives it by contradiction. If `u > r`, then `χ(K+D-C) > 0`,
which is incompatible with the vanishing of `H⁰(K+D)` and `H⁰(C-D)`.
The arithmetic half of that argument is proved here as `chi_doubled` and `chi_pos_of_gt`.
-/

namespace OrbitRay

/-- Twice the intersection number of the doubled classes `(x,Y)` and `(x',Y')`. -/
def dint (x Y x' Y' : ℤ) : ℤ := x * Y' + x' * Y

/-- Forward difference of type `X_t = (-1,t)` with `t ∈ ℤ + 1/2`. In doubled form this is `(-1,T)` with `T` odd. -/
def IsX (x Y : ℤ) : Prop := x = -1 ∧ Y % 2 = 1

/-- Forward difference of type `H_u = (u,-1)` with `u` even. In doubled form this is `(u,-2)`. -/
def IsH (x Y : ℤ) : Prop := Y = -2 ∧ x % 2 = 0

/-- A forward difference is one of the two types above. -/
def IsFwd (x Y : ℤ) : Prop := IsX x Y ∨ IsH x Y

/-- Basis checks. These cover `Q₁² = 1`, `Q₂² = -1`, `Q₁Q₂ = 0`, `A² = 0`, `A·B = 1`, `B² = 0`,
`C² = -r`, `K·C = 2r - 1`, `K = 3Q₁ - Q₂`, and `H_{-2} + K = B`. All values are doubled. -/
theorem basis_check (r : ℤ) :
    dint 1 1 1 1 = 2 ∧ dint 1 (-1) 1 (-1) = -2 ∧ dint 1 1 1 (-1) = 0 ∧
    dint 1 0 1 0 = 0 ∧ dint 1 0 0 2 = 2 ∧ dint 0 2 0 2 = 0 ∧
    dint r (-1) r (-1) = -2 * r ∧ dint 2 4 r (-1) = 2 * (2 * r - 1) ∧
    (3 * 1 - 1 = (2:ℤ) ∧ 3 * 1 - (-1) = (4:ℤ)) ∧
    (-2 + 2 = (0:ℤ) ∧ -2 + 4 = (2:ℤ)) := by
  simp only [dint]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by ring, by ring, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Nef test. If `x > 0`, `Y > 0` and `x ≤ Y`, then the class meets `C` nonnegatively,
that is, `rY - x ≥ 0`. -/
theorem nef_test (x Y r : ℤ) (hr : 0 < r) (hx : 0 < x) (hY : 0 < Y) (hxY : x ≤ Y) :
    0 ≤ dint x Y r (-1) := by
  unfold dint
  nlinarith [mul_nonneg (show (0:ℤ) ≤ r - 1 by omega) hY.le]

/-! ### Parity constraints on lists of forward differences -/

/-- Two classes of type `H` cannot differ by a forward difference. -/
theorem two_H (x1 Y1 x2 Y2 : ℤ) (h1 : IsH x1 Y1) (h2 : IsH x2 Y2) :
    ¬ IsFwd (x2 - x1) (Y2 - Y1) := by
  unfold IsFwd IsX IsH at *
  omega

/-- Two classes of type `X` that differ by a forward difference have second coordinates
decreasing by one. In doubled form the decrease is two. -/
theorem two_X (x1 Y1 x2 Y2 : ℤ) (h1 : IsX x1 Y1) (h2 : IsX x2 Y2)
    (h : IsFwd (x2 - x1) (Y2 - Y1)) : Y2 = Y1 - 2 := by
  unfold IsFwd IsX IsH at *
  omega

/-- There are never three classes of type `X` with all pairwise differences forward. -/
theorem three_X (x1 Y1 x2 Y2 x3 Y3 : ℤ) (h1 : IsX x1 Y1) (h2 : IsX x2 Y2) (h3 : IsX x3 Y3)
    (h12 : IsFwd (x2 - x1) (Y2 - Y1)) (h23 : IsFwd (x3 - x2) (Y3 - Y2))
    (h13 : IsFwd (x3 - x1) (Y3 - Y1)) : False := by
  unfold IsFwd IsX IsH at *
  omega

/-- An `H_u` that precedes an `X_t` has `u = 0`. -/
theorem H_before_X (x1 Y1 x2 Y2 : ℤ) (h1 : IsH x1 Y1) (h2 : IsX x2 Y2)
    (h : IsFwd (x2 - x1) (Y2 - Y1)) : x1 = 0 := by
  unfold IsFwd IsX IsH at *
  omega

/-- An `H_u` that follows an `X_t` has `u = -2`. -/
theorem X_before_H (x1 Y1 x2 Y2 : ℤ) (h1 : IsX x1 Y1) (h2 : IsH x2 Y2)
    (h : IsFwd (x2 - x1) (Y2 - Y1)) : x2 = -2 := by
  unfold IsFwd IsX IsH at *
  omega

/-! ### Rotation normalizations -/

/-- Componentwise difference of two doubled classes. -/
def psub (v t : ℤ × ℤ) : ℤ × ℤ := (v.1 - t.1, v.2 - t.2)

/-- The list `0, -B, -A+(c-1)B, -A+(c-2)B` in doubled coordinates, with `C2 = 2c` odd. -/
def listOf4 (C2 : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  ((0, 0), (0, -2), (-1, C2 - 2), (-1, C2 - 4))

/-- Rotation of a list. The last entry moves to the front and `K = (2,4)` is added to it. -/
def rot4 (l : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
    (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  ((l.2.2.2.1 + 2, l.2.2.2.2 + 4), l.1, l.2.1, l.2.2.1)

/-- Translation of every entry of a list by `-t`. -/
def trans4 (t : ℤ × ℤ) (l : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
    (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  (psub l.1 t, psub l.2.1 t, psub l.2.2.1 t, psub l.2.2.2 t)

/-- Two rotations of the complete list followed by a translation change `c` to `-c`. -/
theorem rotate_twice (C2 : ℤ) :
    trans4 (1, C2 + 2) (rot4 (rot4 (listOf4 C2))) = listOf4 (-C2) := by
  simp only [trans4, rot4, listOf4, psub, Prod.mk.injEq]
  omega

/-- Hence we may assume `c ≥ 1/2`. In doubled form, an odd `C2` satisfies `C2 ≥ 1` or `-C2 ≥ 1`.
Moreover, `-C2` is again odd. -/
theorem normalize_c (C2 : ℤ) (h : C2 % 2 = 1) : (1 ≤ C2 ∨ 1 ≤ -C2) ∧ (-C2) % 2 = 1 := by
  omega

/-- Rotation of the pair `0, H_u` gives `0, H_{-2-u}`. Hence we may take `u ≥ 0`. -/
theorem H_rotation (u : ℤ) (hu : u % 2 = 0) :
    psub (u + 2, -2 + 4) (u + 2, -2 + 4) = (0, 0) ∧
    psub (0, 0) (u + 2, -2 + 4) = (-2 - u, -2) ∧
    (-2 - u) % 2 = 0 ∧ (0 ≤ u ∨ 0 ≤ -2 - u) := by
  refine ⟨?_, ?_, by omega, by omega⟩
  · simp only [psub, Prod.mk.injEq]
    constructor <;> ring
  · simp only [psub, Prod.mk.injEq]
    constructor <;> ring

/-! ### Forward links in the normalized list -/

/-- A forward difference in the normalized list is `-B = (0,-2)` or `(-1,T)` with `T` odd and
`T ≥ -3`. The bound is `t ≥ -3/2` before doubling. -/
def ListDiff (x Y : ℤ) : Prop := (x = 0 ∧ Y = -2) ∨ (x = -1 ∧ Y % 2 = 1 ∧ -3 ≤ Y)

/-- Each of the six differences of the list with `c ≥ 1/2` has the form `ListDiff`. -/
theorem list_diffs (C2 : ℤ) (hodd : C2 % 2 = 1) (hc : 1 ≤ C2) :
    ListDiff (0 - 0) (-2 - 0) ∧ ListDiff (-1 - 0) (C2 - 2 - 0) ∧
    ListDiff (-1 - 0) (C2 - 4 - 0) ∧ ListDiff (-1 - 0) (C2 - 2 - (-2)) ∧
    ListDiff (-1 - 0) (C2 - 4 - (-2)) ∧ ListDiff (-1 - (-1)) (C2 - 4 - (C2 - 2)) := by
  unfold ListDiff
  omega

/-- Every list difference is a forward difference. -/
theorem listDiff_isFwd (x Y : ℤ) (h : ListDiff x Y) : IsFwd x Y := by
  unfold ListDiff at h
  unfold IsFwd IsX IsH
  omega

-- Scope: forward links. For `a ≥ 0`, `D - aK` has negative first coordinate or equals `-B`.
-- For `a ≥ 1`, `D + aK` takes one of the two displayed forms.
-- It satisfies `X > 0`, `Y > 0`, `X ≤ Y` and meets `C` nonnegatively.
theorem forward_link (x Y r : ℤ) (h : ListDiff x Y) (hr : 0 < r) :
    (∀ a : ℤ, 0 ≤ a → x - 2 * a < 0 ∨ (x - 2 * a = 0 ∧ Y - 4 * a = -2)) ∧
    (∀ a : ℤ, 1 ≤ a →
      ((x + 2 * a = 2 * a ∧ Y + 4 * a = 4 * a - 2) ∨
        (∃ T : ℤ, T % 2 = 1 ∧ -3 ≤ T ∧ x + 2 * a = 2 * a - 1 ∧ Y + 4 * a = 4 * a + T)) ∧
      0 < x + 2 * a ∧ 0 < Y + 4 * a ∧ x + 2 * a ≤ Y + 4 * a ∧
      0 ≤ dint (x + 2 * a) (Y + 4 * a) r (-1)) := by
  unfold ListDiff at h
  constructor
  · intro a ha
    omega
  · intro a ha
    have hpos : 0 < x + 2 * a ∧ 0 < Y + 4 * a ∧ x + 2 * a ≤ Y + 4 * a := by
      omega
    refine ⟨?_, hpos.1, hpos.2.1, hpos.2.2,
      nef_test _ _ r hr hpos.1 hpos.2.1 hpos.2.2⟩
    rcases h with ⟨hx, hY⟩ | ⟨hx, hY, hT⟩
    · left
      omega
    · right
      exact ⟨Y, hY, hT, by omega, by ring⟩

-- Scope: self links of positive gap. For `a ≥ 1`, `aK = (2a,4a)` is big and nef,
-- and `-aK` has negative first coordinate.
theorem self_link (r a : ℤ) (hr : 0 < r) (ha : 1 ≤ a) :
    0 < 2 * a ∧ 0 < 4 * a ∧ 2 * a ≤ 4 * a ∧ 0 ≤ dint (2 * a) (4 * a) r (-1) ∧
    0 - 2 * a < 0 := by
  refine ⟨by omega, by omega, by omega,
    nef_test _ _ r hr (by omega) (by omega) (by omega), by omega⟩

/-! ### Pairs with difference `H_u` -/

/-- Riemann–Roch numerics for `L = K + D - C` with `D = H_u = (u,-2)` and `C = (r,-1)`.
Assuming `χ(O) = 1`, we have `χ(L) = 1 + L·(L-K)/2`. Then
`4χ(L) = 4 + dint(L, L - K) = 2(u + 1 - r)`. -/
theorem chi_doubled (u r : ℤ) :
    4 + dint (2 + u - r) (4 + (-2) - (-1)) (u - r) (-2 - (-1)) = 2 * (u + 1 - r) := by
  unfold dint
  ring

/-- Exclusion arithmetic. If `u` is even, `r` is odd and `u > r`, then `χ(K+D-C) > 0`. -/
theorem chi_pos_of_gt (u r : ℤ) (hue : u % 2 = 0) (hro : r % 2 = 1) (h : r < u) :
    0 < u + 1 - r := by
  omega

-- Scope: the `H_u` case with `u ≥ 0`. We assume `u` even, `r > 0` odd, `a ≥ 1`, and `u ≤ r`.
-- The hypothesis `u ≤ r` is the geometric input, obtained in the paper from the
-- exclusion `u > r` via `chi_pos_of_gt`.
-- We prove `u ≤ r - 1`.
-- We prove that `D - bK - C` has negative first coordinate for all `b ≥ 0`.
-- We prove that `D + aK = (u+2a, 4a-2)` is positive with positive square.
-- Finally we prove both displayed intersection inequalities, doubled, and nefness against `C`.
theorem H_link (u r a : ℤ) (hu0 : 0 ≤ u) (hue : u % 2 = 0) (hr : 0 < r) (hro : r % 2 = 1)
    (hur : u ≤ r) (ha : 1 ≤ a) :
    u ≤ r - 1 ∧ (∀ b : ℤ, 0 ≤ b → u - 2 * b - r < 0) ∧
    0 < u + 2 * a ∧ 0 < -2 + 4 * a ∧
    0 < dint (u + 2 * a) (-2 + 4 * a) (u + 2 * a) (-2 + 4 * a) ∧
    dint (u + 2 * a) (-2 + 4 * a) r (-1) ≥ (4 * a - 3) * r - 2 * a + 1 ∧
    (4 * a - 3) * r - 2 * a + 1 ≥ 2 * a - 2 ∧
    0 ≤ dint (u + 2 * a) (-2 + 4 * a) r (-1) := by
  have h1 : u ≤ r - 1 := by omega
  have h2 : (4 * a - 3) * r - 2 * a + 1 ≥ 2 * a - 2 := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ 4 * a - 3 by omega) (show (0:ℤ) ≤ r - 1 by omega)]
  have h3 : dint (u + 2 * a) (-2 + 4 * a) r (-1) ≥ (4 * a - 3) * r - 2 * a + 1 := by
    unfold dint
    nlinarith [h1]
  have h4 : 0 < dint (u + 2 * a) (-2 + 4 * a) (u + 2 * a) (-2 + 4 * a) := by
    unfold dint
    have := mul_pos (show (0:ℤ) < u + 2 * a by omega) (show (0:ℤ) < -2 + 4 * a by omega)
    nlinarith [this]
  have h5 : 0 ≤ dint (u + 2 * a) (-2 + 4 * a) r (-1) := by
    have : (0:ℤ) ≤ 2 * a - 2 := by omega
    linarith [h2, h3]
  exact ⟨h1, fun b hb => by omega, by omega, by omega, h4, h3, h2, h5⟩

end OrbitRay

#print axioms OrbitRay.basis_check
#print axioms OrbitRay.nef_test
#print axioms OrbitRay.two_H
#print axioms OrbitRay.two_X
#print axioms OrbitRay.three_X
#print axioms OrbitRay.H_before_X
#print axioms OrbitRay.X_before_H
#print axioms OrbitRay.rotate_twice
#print axioms OrbitRay.normalize_c
#print axioms OrbitRay.H_rotation
#print axioms OrbitRay.list_diffs
#print axioms OrbitRay.listDiff_isFwd
#print axioms OrbitRay.forward_link
#print axioms OrbitRay.self_link
#print axioms OrbitRay.chi_doubled
#print axioms OrbitRay.chi_pos_of_gt
#print axioms OrbitRay.H_link
