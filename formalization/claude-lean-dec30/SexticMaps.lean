import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SexticMaps

Algebraic core of Section 2 (dominating products) of the manuscript.

We work at a fixed value of `x` and write `F` for the value `f(x)` in an
arbitrary field `K`. The identities hold in every field, so in particular over
a characteristic-zero field. Throughout we stay on the affine chart where
`a`, `v` (product side) and `h`, `y` or `h`, `z` (surface side) are nonzero.

Out of scope: the projective and K3 geometry, the residue forms and the
Hodge-dimension tables. Only the birational and fibre algebra is formalized.

Case `N = 14`, `l = 7`:
* product: `a^14 = F`, `v^14 = t^7 (t-1)`;
* surface: `y^2 = h^7 + F`;
* map: `u = a/v`, `h = t u^2`, `y = h^4/u`.

Case `N = 9`, `l = 3`:
* product: `a^9 = F`, `v^9 = t^3 (t-1)`;
* surface: `h z^3 = h^3 + F`;
* map: `u = a/v`, `h = t u^3`, `z = h/u`.
-/

namespace SexticMaps

variable {K : Type*} [Field K]

/-! ## Case N = 14 -/

/-- Forward calculation for `N = 14`. We get `h^7 (t-1) = a^14`, the surface
equation `y^2 = h^7 + F`, and the recovery relations `y u = h^4` and
`h^7 t = y^2`. -/
theorem forward14 (F a v t u h y : K) (ha0 : a ≠ 0) (hv0 : v ≠ 0)
    (ha : a ^ 14 = F) (hB : v ^ 14 = t ^ 7 * (t - 1))
    (hu : u = a / v) (hh : h = t * u ^ 2) (hy : y = h ^ 4 / u) :
    h ^ 7 * (t - 1) = a ^ 14 ∧ y ^ 2 = h ^ 7 + F ∧ y * u = h ^ 4 ∧ h ^ 7 * t = y ^ 2 := by
  have hu0 : u ≠ 0 := by rw [hu]; exact div_ne_zero ha0 hv0
  have huv : u * v = a := by rw [hu]; field_simp
  have hF : h ^ 7 * (t - 1) = a ^ 14 := by
    calc h ^ 7 * (t - 1) = u ^ 14 * (t ^ 7 * (t - 1)) := by rw [hh]; ring
      _ = u ^ 14 * v ^ 14 := by rw [hB]
      _ = (u * v) ^ 14 := by ring
      _ = a ^ 14 := by rw [huv]
  have hyu : y * u = h ^ 4 := by rw [hy]; field_simp
  have key : (y ^ 2 - h ^ 7 * t) * u ^ 2 = 0 := by
    calc (y ^ 2 - h ^ 7 * t) * u ^ 2 = (y * u) ^ 2 - h ^ 7 * (t * u ^ 2) := by ring
      _ = (h ^ 4) ^ 2 - h ^ 7 * h := by rw [hyu, ← hh]
      _ = 0 := by ring
  have hyt : y ^ 2 = h ^ 7 * t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hu0)
    linear_combination key
  refine ⟨hF, ?_, hyu, hyt.symm⟩
  linear_combination hyt + hF + ha

/-- Reverse calculation for `N = 14`. Start from a point of `y^2 = h^7 + F`
with `h` and `y` nonzero, and put `u = h^4/y` and `t = y^2/h^7`. The forward
map sends `(u, t)` back to `(h, y)`. Every root `v` of `v^14 = t^7 (t-1)`
gives `(u v)^14 = F`, and all such roots are nonzero when `F ≠ 0`. -/
theorem reverse14 (F h y u t : K) (hh0 : h ≠ 0) (hy0 : y ≠ 0)
    (hS : y ^ 2 = h ^ 7 + F) (hu : u = h ^ 4 / y) (ht : t = y ^ 2 / h ^ 7) :
    h ^ 7 * (t - 1) = F ∧ t * u ^ 2 = h ∧ h ^ 4 / u = y ∧
      (∀ v : K, v ^ 14 = t ^ 7 * (t - 1) → (u * v) ^ 14 = F) ∧
      (F ≠ 0 → ∀ v : K, v ^ 14 = t ^ 7 * (t - 1) → v ≠ 0) := by
  have hyu : y * u = h ^ 4 := by rw [hu]; field_simp
  have hht : h ^ 7 * t = y ^ 2 := by rw [ht]; field_simp
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hyu
    exact pow_ne_zero 4 hh0 hyu.symm
  have hF : h ^ 7 * (t - 1) = F := by linear_combination hht + hS
  have htu : t * u ^ 2 = h := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hy0)
    linear_combination t * (y * u + h ^ 4) * hyu + h * hht
  refine ⟨hF, htu, ?_, ?_, ?_⟩
  · rw [← hyu]; field_simp
  · intro v hv
    calc (u * v) ^ 14 = u ^ 14 * v ^ 14 := by ring
      _ = u ^ 14 * (t ^ 7 * (t - 1)) := by rw [hv]
      _ = (t * u ^ 2) ^ 7 * (t - 1) := by ring
      _ = h ^ 7 * (t - 1) := by rw [htu]
      _ = F := hF
  · intro hF0 v hv hv0
    have h1 : t ^ 7 * (t - 1) = 0 := by
      rw [← hv, hv0, zero_pow (by norm_num)]
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hht
      exact pow_ne_zero 2 hy0 hht.symm
    have ht1 : t - 1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hF
      exact hF0 hF.symm
    exact mul_ne_zero (pow_ne_zero 7 ht0) ht1 h1

/-- Fibre bijection for `N = 14`, with `F ≠ 0`. The points `(a, v, t)` of the
product chart over a point `(h, y)` of the surface chart are in bijection with
the roots `v` of `v^14 = t₀^7 (t₀ - 1)`, where `t₀ = y^2/h^7`. The inverse map
is `v ↦ (u₀ v, v, t₀)` with `u₀ = h^4/y`. -/
theorem fibre14 (F h y u t : K) (hh0 : h ≠ 0) (hy0 : y ≠ 0) (hF0 : F ≠ 0)
    (hS : y ^ 2 = h ^ 7 + F) (hu : u = h ^ 4 / y) (ht : t = y ^ 2 / h ^ 7) :
    Nonempty ({p : K × K × K // p.1 ^ 14 = F ∧ p.2.1 ^ 14 = p.2.2 ^ 7 * (p.2.2 - 1) ∧
        p.2.1 ≠ 0 ∧ p.2.2 * (p.1 / p.2.1) ^ 2 = h ∧
        (p.2.2 * (p.1 / p.2.1) ^ 2) ^ 4 / (p.1 / p.2.1) = y} ≃
      {v : K // v ^ 14 = t ^ 7 * (t - 1)}) := by
  obtain ⟨_, htu, huy, hroot, hnz⟩ := reverse14 F h y u t hh0 hy0 hS hu ht
  have hrec : ∀ a v s : K, a ^ 14 = F → v ^ 14 = s ^ 7 * (s - 1) → v ≠ 0 →
      s * (a / v) ^ 2 = h → (s * (a / v) ^ 2) ^ 4 / (a / v) = y → a = u * v ∧ s = t := by
    intro a v s ha hv hv0 hh hy
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at ha
      apply hF0
      rw [← ha]
      exact zero_pow (by norm_num)
    rw [hh] at hy
    obtain ⟨-, -, hyu, hht⟩ :=
      forward14 F a v s (a / v) h y ha0 hv0 ha hv rfl hh.symm hy.symm
    constructor
    · have h1 : a / v = u := by
        rw [hu]
        exact eq_div_of_mul_eq hy0 (by rw [mul_comm]; exact hyu)
      rw [← h1]
      field_simp
    · rw [ht]
      exact eq_div_of_mul_eq (pow_ne_zero 7 hh0) (by rw [mul_comm]; exact hht)
  exact ⟨{
    toFun := fun p => ⟨p.1.2.1, by
      rcases p with ⟨⟨a, v, s⟩, ha, hv, hv0, hh, hy⟩
      obtain ⟨-, hs⟩ := hrec a v s ha hv hv0 hh hy
      rw [← hs]
      exact hv⟩
    invFun := fun v => ⟨(u * v.1, v.1, t), by
      have hv0 : v.1 ≠ 0 := hnz hF0 v.1 v.2
      have huv : u * v.1 / v.1 = u := by field_simp
      refine ⟨hroot v.1 v.2, v.2, hv0, ?_, ?_⟩
      · show t * (u * v.1 / v.1) ^ 2 = h
        rw [huv]; exact htu
      · show (t * (u * v.1 / v.1) ^ 2) ^ 4 / (u * v.1 / v.1) = y
        rw [huv, htu]; exact huy⟩
    left_inv := by
      rintro ⟨⟨a, v, s⟩, ha, hv, hv0, hh, hy⟩
      obtain ⟨h1, h2⟩ := hrec a v s ha hv hv0 hh hy
      apply Subtype.ext
      show (u * v, v, t) = (a, v, s)
      rw [h1, h2]
    right_inv := by
      intro v
      rfl }⟩

/-! ## Case N = 9 -/

/-- Forward calculation for `N = 9`. We get `h^3 (t-1) = a^9`, the surface
equation `h z^3 = h^3 + F`, and the recovery relations `z u = h` and
`h^2 t = z^3`. -/
theorem forward9 (F a v t u h z : K) (ha0 : a ≠ 0) (hv0 : v ≠ 0)
    (ha : a ^ 9 = F) (hB : v ^ 9 = t ^ 3 * (t - 1))
    (hu : u = a / v) (hh : h = t * u ^ 3) (hz : z = h / u) :
    h ^ 3 * (t - 1) = a ^ 9 ∧ h * z ^ 3 = h ^ 3 + F ∧ z * u = h ∧ h ^ 2 * t = z ^ 3 := by
  have hu0 : u ≠ 0 := by rw [hu]; exact div_ne_zero ha0 hv0
  have huv : u * v = a := by rw [hu]; field_simp
  have hF : h ^ 3 * (t - 1) = a ^ 9 := by
    calc h ^ 3 * (t - 1) = u ^ 9 * (t ^ 3 * (t - 1)) := by rw [hh]; ring
      _ = u ^ 9 * v ^ 9 := by rw [hB]
      _ = (u * v) ^ 9 := by ring
      _ = a ^ 9 := by rw [huv]
  have hzu : z * u = h := by rw [hz]; field_simp
  have key : (z ^ 3 - h ^ 2 * t) * u ^ 3 = 0 := by
    calc (z ^ 3 - h ^ 2 * t) * u ^ 3 = (z * u) ^ 3 - h ^ 2 * (t * u ^ 3) := by ring
      _ = h ^ 3 - h ^ 2 * h := by rw [hzu, ← hh]
      _ = 0 := by ring
  have hzt : z ^ 3 = h ^ 2 * t := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hu0)
    linear_combination key
  refine ⟨hF, ?_, hzu, hzt.symm⟩
  linear_combination h * hzt + hF + ha

/-- Reverse calculation for `N = 9`. Start from a point of `h z^3 = h^3 + F`
with `h` and `z` nonzero, and put `u = h/z` and `t = z^3/h^2`. The forward map
sends `(u, t)` back to `(h, z)`. Every root `v` of `v^9 = t^3 (t-1)` gives
`(u v)^9 = F`, and all such roots are nonzero when `F ≠ 0`. -/
theorem reverse9 (F h z u t : K) (hh0 : h ≠ 0) (hz0 : z ≠ 0)
    (hS : h * z ^ 3 = h ^ 3 + F) (hu : u = h / z) (ht : t = z ^ 3 / h ^ 2) :
    h ^ 3 * (t - 1) = F ∧ t * u ^ 3 = h ∧ h / u = z ∧
      (∀ v : K, v ^ 9 = t ^ 3 * (t - 1) → (u * v) ^ 9 = F) ∧
      (F ≠ 0 → ∀ v : K, v ^ 9 = t ^ 3 * (t - 1) → v ≠ 0) := by
  have hzu : z * u = h := by rw [hu]; field_simp
  have hht : h ^ 2 * t = z ^ 3 := by rw [ht]; field_simp
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hzu
    exact hh0 hzu.symm
  have hF : h ^ 3 * (t - 1) = F := by linear_combination h * hht + hS
  have htu : t * u ^ 3 = h := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hz0)
    linear_combination t * ((z * u) ^ 2 + z * u * h + h ^ 2) * hzu + h * hht
  refine ⟨hF, htu, ?_, ?_, ?_⟩
  · rw [← hzu]; field_simp
  · intro v hv
    calc (u * v) ^ 9 = u ^ 9 * v ^ 9 := by ring
      _ = u ^ 9 * (t ^ 3 * (t - 1)) := by rw [hv]
      _ = (t * u ^ 3) ^ 3 * (t - 1) := by ring
      _ = h ^ 3 * (t - 1) := by rw [htu]
      _ = F := hF
  · intro hF0 v hv hv0
    have h1 : t ^ 3 * (t - 1) = 0 := by
      rw [← hv, hv0, zero_pow (by norm_num)]
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hht
      exact pow_ne_zero 3 hz0 hht.symm
    have ht1 : t - 1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hF
      exact hF0 hF.symm
    exact mul_ne_zero (pow_ne_zero 3 ht0) ht1 h1

/-- Fibre bijection for `N = 9`, with `F ≠ 0`. The points `(a, v, t)` of the
product chart over a point `(h, z)` of the surface chart are in bijection with
the roots `v` of `v^9 = t₀^3 (t₀ - 1)`, where `t₀ = z^3/h^2`. The inverse map
is `v ↦ (u₀ v, v, t₀)` with `u₀ = h/z`. -/
theorem fibre9 (F h z u t : K) (hh0 : h ≠ 0) (hz0 : z ≠ 0) (hF0 : F ≠ 0)
    (hS : h * z ^ 3 = h ^ 3 + F) (hu : u = h / z) (ht : t = z ^ 3 / h ^ 2) :
    Nonempty ({p : K × K × K // p.1 ^ 9 = F ∧ p.2.1 ^ 9 = p.2.2 ^ 3 * (p.2.2 - 1) ∧
        p.2.1 ≠ 0 ∧ p.2.2 * (p.1 / p.2.1) ^ 3 = h ∧
        (p.2.2 * (p.1 / p.2.1) ^ 3) / (p.1 / p.2.1) = z} ≃
      {v : K // v ^ 9 = t ^ 3 * (t - 1)}) := by
  obtain ⟨_, htu, huz, hroot, hnz⟩ := reverse9 F h z u t hh0 hz0 hS hu ht
  have hrec : ∀ a v s : K, a ^ 9 = F → v ^ 9 = s ^ 3 * (s - 1) → v ≠ 0 →
      s * (a / v) ^ 3 = h → (s * (a / v) ^ 3) / (a / v) = z → a = u * v ∧ s = t := by
    intro a v s ha hv hv0 hh hz
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at ha
      apply hF0
      rw [← ha]
      exact zero_pow (by norm_num)
    rw [hh] at hz
    obtain ⟨-, -, hzu, hht⟩ :=
      forward9 F a v s (a / v) h z ha0 hv0 ha hv rfl hh.symm hz.symm
    constructor
    · have h1 : a / v = u := by
        rw [hu]
        exact eq_div_of_mul_eq hz0 (by rw [mul_comm]; exact hzu)
      rw [← h1]
      field_simp
    · rw [ht]
      exact eq_div_of_mul_eq (pow_ne_zero 2 hh0) (by rw [mul_comm]; exact hht)
  exact ⟨{
    toFun := fun p => ⟨p.1.2.1, by
      rcases p with ⟨⟨a, v, s⟩, ha, hv, hv0, hh, hz⟩
      obtain ⟨-, hs⟩ := hrec a v s ha hv hv0 hh hz
      rw [← hs]
      exact hv⟩
    invFun := fun v => ⟨(u * v.1, v.1, t), by
      have hv0 : v.1 ≠ 0 := hnz hF0 v.1 v.2
      have huv : u * v.1 / v.1 = u := by field_simp
      refine ⟨hroot v.1 v.2, v.2, hv0, ?_, ?_⟩
      · show t * (u * v.1 / v.1) ^ 3 = h
        rw [huv]; exact htu
      · show (t * (u * v.1 / v.1) ^ 3) / (u * v.1 / v.1) = z
        rw [huv, htu]; exact huz⟩
    left_inv := by
      rintro ⟨⟨a, v, s⟩, ha, hv, hv0, hh, hz⟩
      obtain ⟨h1, h2⟩ := hrec a v s ha hv hv0 hh hz
      apply Subtype.ext
      show (u * v, v, t) = (a, v, s)
      rw [h1, h2]
    right_inv := by
      intro v
      rfl }⟩

end SexticMaps

-- Scope: forward identities for N = 14: h^7 (t-1) = a^14, y^2 = h^7 + F, recovery of u and t.
#print axioms SexticMaps.forward14
-- Scope: reverse reconstruction for N = 14, with (u v)^14 = F for every root v.
#print axioms SexticMaps.reverse14
-- Scope: generic fibre over (h, y) is in bijection with the roots v for N = 14.
#print axioms SexticMaps.fibre14
-- Scope: forward identities for N = 9: h^3 (t-1) = a^9, h z^3 = h^3 + F, recovery of u and t.
#print axioms SexticMaps.forward9
-- Scope: reverse reconstruction for N = 9, with (u v)^9 = F for every root v.
#print axioms SexticMaps.reverse9
-- Scope: generic fibre over (h, z) is in bijection with the roots v for N = 9.
#print axioms SexticMaps.fibre9
