import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# CycleParameters

Formalization of the parameter-variety facts used around equation (4) of the
manuscript: the complementary entry `u*x*z + v*w*y` with `u*v ≠ 0`, where
`x, y, w, z` are the arrow coefficients of `CD, DC, C D̄, D̄ C`.

The "irreducibility" of the torus hypersurface is replaced by an explicit
reversible parameterization of it by the 3-torus `(x, y, w)`. Field
irreducibility of a torus is not formalized. The square-root property of the
base field is an explicit hypothesis `hsq`. It is used only for the witnesses.
-/

namespace CycleParameters

variable {K : Type*} [Field K]

/-- Scope: dominance of `(x,y,w,z) ↦ (x*y, w*z)` on the hypersurface `u x z + v w y = 0`
inside the arrow torus, with explicit witnesses, over a field where every element is a square. -/
theorem arrow_witnesses (hsq : ∀ a : K, ∃ s : K, s * s = a) {u v A B : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ x y w z : K, x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 ∧ z ≠ 0 ∧
      u * x * z + v * w * y = 0 ∧ x * y = A ∧ w * z = B := by
  have hc : -(u * B) * (v * A)⁻¹ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hu hB)) (inv_ne_zero (mul_ne_zero hv hA))
  obtain ⟨s, hs⟩ := hsq (-(u * B) * (v * A)⁻¹)
  have hs0 : s ≠ 0 := by
    intro h
    apply hc
    rw [← hs, h, mul_zero]
  refine ⟨1, A, s, -(v * A * s) * u⁻¹, one_ne_zero, hA, hs0, ?_, ?_, one_mul A, ?_⟩
  · exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hv hA) hs0)) (inv_ne_zero hu)
  · calc u * 1 * (-(v * A * s) * u⁻¹) + v * s * A
          = -(v * A * s) * (u * u⁻¹) + v * s * A := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hu]; ring
  · calc s * (-(v * A * s) * u⁻¹) = -(v * A) * (s * s) * u⁻¹ := by ring
      _ = -(v * A) * (-(u * B) * (v * A)⁻¹) * u⁻¹ := by rw [hs]
      _ = B * ((v * A) * (v * A)⁻¹) * (u * u⁻¹) := by ring
      _ = B := by rw [mul_inv_cancel₀ (mul_ne_zero hv hA), mul_inv_cancel₀ hu, mul_one, mul_one]

/-- The 3-torus of parameters `(x, y, w)`. -/
def torus3 : Set (K × K × K) := {p | p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0}

/-- The hypersurface `u x z + v w y = 0` in the arrow torus. Coordinates are `(x, y, w, z)`. -/
def hyp (u v : K) : Set (K × K × K × K) :=
  {q | q.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧
    u * q.1 * q.2.2.2 + v * q.2.2.1 * q.2.1 = 0}

/-- Explicit parameterization `(x, y, w) ↦ (x, y, w, -(v w y)/(u x))`. -/
def param (u v : K) (p : K × K × K) : K × K × K × K :=
  (p.1, p.2.1, p.2.2, -(v * p.2.2 * p.2.1) * (u * p.1)⁻¹)

/-- Inverse map: forget `z`. -/
def proj (q : K × K × K × K) : K × K × K := (q.1, q.2.1, q.2.2.1)

theorem proj_param (u v : K) (p : K × K × K) : proj (param u v p) = p := by
  obtain ⟨a, b, c⟩ := p
  rfl

theorem param_mem {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) {p : K × K × K}
    (hp : p ∈ (torus3 : Set (K × K × K))) : param u v p ∈ hyp u v := by
  obtain ⟨x, y, w⟩ := p
  simp only [torus3, Set.mem_setOf_eq] at hp
  obtain ⟨hx, hy, hw⟩ := hp
  have hux : u * x ≠ 0 := mul_ne_zero hu hx
  show x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 ∧ -(v * w * y) * (u * x)⁻¹ ≠ 0 ∧
    u * x * (-(v * w * y) * (u * x)⁻¹) + v * w * y = 0
  refine ⟨hx, hy, hw,
    mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hv hw) hy)) (inv_ne_zero hux), ?_⟩
  calc u * x * (-(v * w * y) * (u * x)⁻¹) + v * w * y
      = -(v * w * y) * ((u * x) * (u * x)⁻¹) + v * w * y := by ring
    _ = 0 := by rw [mul_inv_cancel₀ hux]; ring

theorem param_proj {u v : K} (hu : u ≠ 0) {q : K × K × K × K} (hq : q ∈ hyp u v) :
    param u v (proj q) = q := by
  obtain ⟨x, y, w, z⟩ := q
  simp only [hyp, Set.mem_setOf_eq] at hq
  obtain ⟨hx, _hy, _hw, _hz, he⟩ := hq
  have hux : u * x ≠ 0 := mul_ne_zero hu hx
  have hz' : -(v * w * y) * (u * x)⁻¹ = z := by
    have h1 : -(v * w * y) = (u * x) * z := by linear_combination -he
    rw [h1, mul_comm (u * x) z, mul_assoc, mul_inv_cancel₀ hux, mul_one]
  show (x, y, w, -(v * w * y) * (u * x)⁻¹) = (x, y, w, z)
  rw [hz']

/-- Scope: irreducibility substitute. The explicit map `param` is a bijection from the
3-torus onto the hypersurface `u x z + v w y = 0` in the arrow 4-torus, with inverse `proj`. -/
theorem param_bijOn {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    Set.BijOn (param u v) (torus3 : Set (K × K × K)) (hyp u v) := by
  refine ⟨fun p hp => param_mem hu hv hp, ?_, ?_⟩
  · intro p _ q _ h
    rw [← proj_param u v p, ← proj_param u v q, h]
  · intro q hq
    have hq' := hq
    obtain ⟨x, y, w, z⟩ := q
    simp only [hyp, Set.mem_setOf_eq] at hq'
    obtain ⟨hx, hy, hw, _hz, _he⟩ := hq'
    refine ⟨proj (x, y, w, z), ?_, param_proj hu hq⟩
    simp only [torus3, proj, Set.mem_setOf_eq]
    exact ⟨hx, hy, hw⟩

/-- First-order expansion of `f = u x z + v w y`. The coefficient of `e` is the linearization. -/
theorem first_order_expansion (u v x y w z a b c d e : K) :
    u * (x + e * a) * (z + e * d) + v * (w + e * c) * (y + e * b)
      = (u * x * z + v * w * y) + e * (u * z * a + v * w * b + v * y * c + u * x * d)
        + e ^ 2 * (u * a * d + v * c * b) := by
  ring

/-- Scope: smoothness. At every point of the hypersurface, the linearization
`(a,b,c,d) ↦ u z a + v w b + v y c + u x d` of `f` is surjective onto `K`. -/
theorem linearization_surjective {u v x y w z : K} (hu : u ≠ 0)
    (hq : (x, y, w, z) ∈ hyp u v) (t : K) :
    ∃ a b c d : K, u * z * a + v * w * b + v * y * c + u * x * d = t := by
  simp only [hyp, Set.mem_setOf_eq] at hq
  have hx : x ≠ 0 := hq.1
  refine ⟨0, 0, 0, t * (u * x)⁻¹, ?_⟩
  calc u * z * 0 + v * w * 0 + v * y * 0 + u * x * (t * (u * x)⁻¹)
      = t * ((u * x) * (u * x)⁻¹) := by ring
    _ = t := by rw [mul_inv_cancel₀ (mul_ne_zero hu hx), mul_one]

/-- Scope: all four products of opposite arrows can be prescribed independently. The two pairs
`(x,y)` and `(w,z)` lie on equation (4). The two additional pairs `(p,q)` and `(r,s)` are
nonzero and unconstrained. -/
theorem four_pairs_witnesses (hsq : ∀ a : K, ∃ s : K, s * s = a) {u v A B C D : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) :
    ∃ x y w z p q r s : K, x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 ∧ z ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0 ∧
      u * x * z + v * w * y = 0 ∧ x * y = A ∧ w * z = B ∧ p * q = C ∧ r * s = D := by
  obtain ⟨x, y, w, z, hx, hy, hw, hz, he, hxy, hwz⟩ := arrow_witnesses hsq hu hv hA hB
  exact ⟨x, y, w, z, C, 1, D, 1, hx, hy, hw, hz, hC, one_ne_zero, hD, one_ne_zero,
    he, hxy, hwz, mul_one C, mul_one D⟩

end CycleParameters

#print axioms CycleParameters.arrow_witnesses
#print axioms CycleParameters.param_bijOn
#print axioms CycleParameters.linearization_surjective
#print axioms CycleParameters.four_pairs_witnesses
