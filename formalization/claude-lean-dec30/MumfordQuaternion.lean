import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# Quaternion relations behind Mumford's fake projective plane (Section 6)

Setting: `A` is an associative ring that is an algebra over a field `K` of
characteristic zero. Scalars act through `algebraMap K A`. Such scalars are
central (`Algebra.commutes`). The data are

* `d = x^2 - 4`,
* `c = 2x - x^2`,
* `Δ = 3x^2 - x^3 - 4`,
* elements `i j : A` with `i^2 = j^2 = d` and `ij + ji = 2c`.

We set `k = (ij - c)/2` and prove `k^2 = Δ` and `ik + ki = 0`.
Assume `d ≠ 0`, `Δ ≠ 0` and that `A` is nontrivial.
Then `1, i, k, ik` are `K`-linearly independent.
The proof uses anticommutators with `i` and with `k`.
Nontriviality cannot be dropped: see `trivial_ring_counterexample`.
-/

namespace MumfordQuaternion

section RingLemmas

variable {A : Type*} [Ring A]

/-- A central factor can be pulled out of an anticommutator. -/
theorem anti_central (h x w : A) (hc : h * x = x * h) :
    x * (h * w) + h * w * x = h * (x * w + w * x) := by
  calc x * (h * w) + h * w * x = (x * h) * w + h * (w * x) := by noncomm_ring
    _ = (h * x) * w + h * (w * x) := by rw [hc]
    _ = h * (x * w + w * x) := by noncomm_ring

/-- The square of a product with a commuting factor. -/
theorem sq_central (h X : A) (hc : h * X = X * h) :
    (h * X) * (h * X) = (h * h) * (X * X) := by
  calc (h * X) * (h * X) = h * (X * h) * X := by noncomm_ring
    _ = h * (h * X) * X := by rw [hc]
    _ = (h * h) * (X * X) := by noncomm_ring

/-- Abstract anticommutation: `i (ij - C) + (ij - C) i = 0`. -/
theorem rel_anti (i j C D : A) (hi : i * i = D) (hij : i * j + j * i = 2 * C)
    (hCi : C * i = i * C) : i * (i * j - C) + (i * j - C) * i = 0 := by
  have hji : j * i = 2 * C - i * j := by rw [← hij]; abel
  calc i * (i * j - C) + (i * j - C) * i
        = (i * i) * j + i * (j * i) - (i * C + C * i) := by noncomm_ring
    _ = D * j + i * (2 * C - i * j) - (i * C + i * C) := by rw [hi, hji, hCi]
    _ = D * j + (2 * (i * C) - (i * i) * j) - (i * C + i * C) := by noncomm_ring
    _ = 0 := by rw [hi]; noncomm_ring

/-- Abstract square: `(ij - C)^2 = C^2 - D^2`. -/
theorem rel_sq (i j C D : A) (hi : i * i = D) (hj : j * j = D)
    (hij : i * j + j * i = 2 * C) (hCi : C * i = i * C) (hCj : C * j = j * C) :
    (i * j - C) * (i * j - C) = C * C - D * D := by
  have hji : j * i = 2 * C - i * j := by rw [← hij]; abel
  calc (i * j - C) * (i * j - C)
        = i * (j * i) * j - (C * i) * j - i * (j * C) + C * C := by noncomm_ring
    _ = i * (2 * C - i * j) * j - (i * C) * j - i * (C * j) + C * C := by
        rw [hji, hCi, ← hCj]
    _ = 2 * (i * C * j) - (i * i) * (j * j) - i * C * j - i * (C * j) + C * C := by
        noncomm_ring
    _ = C * C - D * D := by rw [hi, hj]; noncomm_ring

/-- Expansion of an anticommutator with a combination having central coefficients. -/
theorem anti_expand (a b g e u i k : A) (ha : a * u = u * a) (hb : b * u = u * b)
    (hg : g * u = u * g) (he : e * u = u * e) :
    u * (a + b * i + g * k + e * (i * k)) + (a + b * i + g * k + e * (i * k)) * u
      = 2 * (a * u) + b * (u * i + i * u) + g * (u * k + k * u)
        + e * (u * (i * k) + i * k * u) := by
  calc u * (a + b * i + g * k + e * (i * k)) + (a + b * i + g * k + e * (i * k)) * u
        = (u * a + a * u) + (u * (b * i) + b * i * u) + (u * (g * k) + g * k * u)
          + (u * (e * (i * k)) + e * (i * k) * u) := by noncomm_ring
    _ = _ := by
        rw [anti_central b u i hb, anti_central g u k hg, anti_central e u (i * k) he, ← ha]
        noncomm_ring

/-- The trivial ring must be excluded: there all relations hold but `1` is zero. -/
theorem trivial_ring_counterexample {K : Type*} [Field K] [Algebra K A]
    (i k : A) (h : (1 : A) = 0) :
    ∃ α β γ δ : K, α • (1 : A) + β • i + γ • k + δ • (i * k) = 0 ∧ α ≠ 0 := by
  have hall : ∀ a : A, a = 0 := fun a => by rw [← mul_one a, h, mul_zero]
  exact ⟨1, 0, 0, 0, hall _, one_ne_zero⟩

end RingLemmas

section Algebra

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

/-- `k = (ij - c)/2` with `c = 2x - x^2`. -/
def kq (x : K) (i j : A) : A :=
  algebraMap K A (1 / 2) * (i * j - algebraMap K A (2 * x - x ^ 2))

theorem k_anticomm (x : K) (i j : A) (hi : i * i = algebraMap K A (x ^ 2 - 4))
    (hij : i * j + j * i = algebraMap K A (2 * (2 * x - x ^ 2))) :
    i * kq x i j + kq x i j * i = 0 := by
  have hij' : i * j + j * i = 2 * algebraMap K A (2 * x - x ^ 2) := by
    rw [hij, map_mul, map_ofNat]
  unfold kq
  rw [anti_central (algebraMap K A (1 / 2)) i _ (Algebra.commutes _ i),
    rel_anti i j _ _ hi hij' (Algebra.commutes _ i), mul_zero]

theorem k_sq (x : K) (i j : A) (hi : i * i = algebraMap K A (x ^ 2 - 4))
    (hj : j * j = algebraMap K A (x ^ 2 - 4))
    (hij : i * j + j * i = algebraMap K A (2 * (2 * x - x ^ 2))) :
    kq x i j * kq x i j = algebraMap K A (3 * x ^ 2 - x ^ 3 - 4) := by
  have hij' : i * j + j * i = 2 * algebraMap K A (2 * x - x ^ 2) := by
    rw [hij, map_mul, map_ofNat]
  have hX := rel_sq i j (algebraMap K A (2 * x - x ^ 2)) (algebraMap K A (x ^ 2 - 4))
    hi hj hij' (Algebra.commutes _ i) (Algebra.commutes _ j)
  have hc := Algebra.commutes (1 / 2 : K) (i * j - algebraMap K A (2 * x - x ^ 2))
  unfold kq
  rw [sq_central _ _ hc, hX]
  rw [show (3 * x ^ 2 - x ^ 3 - 4 : K)
      = (1 / 2) * (1 / 2) * ((2 * x - x ^ 2) * (2 * x - x ^ 2) - (x ^ 2 - 4) * (x ^ 2 - 4))
      by ring]
  simp only [map_mul, map_sub]

/-- Key elimination step: from `p u + q = 0` we get `p = q = 0`.
Here `w` anticommutes with `u` and `u^2`, `w^2` are nonzero scalars. -/
theorem scalar_elim [Nontrivial A] (u w : A) (s r p q : K) (hs : s ≠ 0) (hr : r ≠ 0)
    (huu : u * u = algebraMap K A s) (hww : w * w = algebraMap K A r)
    (hanti : w * u + u * w = 0)
    (h : algebraMap K A p * u + algebraMap K A q = 0) : p = 0 ∧ q = 0 := by
  have h1 : w * (algebraMap K A p * u + algebraMap K A q)
      + (algebraMap K A p * u + algebraMap K A q) * w
      = algebraMap K A p * (w * u + u * w) + 2 * (algebraMap K A q * w) := by
    calc _ = (w * algebraMap K A p) * u + algebraMap K A p * (u * w)
            + (w * algebraMap K A q + algebraMap K A q * w) := by noncomm_ring
      _ = (algebraMap K A p * w) * u + algebraMap K A p * (u * w)
            + (algebraMap K A q * w + algebraMap K A q * w) := by
          rw [← Algebra.commutes p w, ← Algebra.commutes q w]
      _ = _ := by noncomm_ring
  rw [h, hanti] at h1
  simp only [mul_zero, zero_mul, add_zero, zero_add] at h1
  have h2 : algebraMap K A (2 * q * r) = 0 := by
    calc algebraMap K A (2 * q * r) = 2 * (algebraMap K A q * w) * w := by
          rw [map_mul, map_mul, map_ofNat, ← hww]; noncomm_ring
      _ = 0 := by rw [← h1, zero_mul]
  have h3 : 2 * q * r = 0 := (algebraMap K A).injective (by rw [h2, map_zero])
  have hq : q = 0 := by
    rcases mul_eq_zero.mp h3 with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exact absurd h5 two_ne_zero
      · exact h5
    · exact absurd h4 hr
  refine ⟨?_, hq⟩
  rw [hq, map_zero, add_zero] at h
  have h6 : algebraMap K A (p * s) = 0 := by
    calc algebraMap K A (p * s) = algebraMap K A p * u * u := by
          rw [map_mul, ← huu, mul_assoc]
      _ = 0 := by rw [h, zero_mul]
  have h7 : p * s = 0 := (algebraMap K A).injective (by rw [h6, map_zero])
  rcases mul_eq_zero.mp h7 with h8 | h8
  · exact h8
  · exact absurd h8 hs

/-- Linear independence of `1, i, k, ik` for a general quaternion pair.
The hypotheses are `i^2 = d`, `k^2 = Δ`, `ik = -ki`, with `d, Δ ≠ 0` in a nontrivial algebra. -/
theorem quat_indep [Nontrivial A] (d Δ : K) (hd : d ≠ 0) (hΔ : Δ ≠ 0) (i k : A)
    (hii : i * i = algebraMap K A d) (hkk : k * k = algebraMap K A Δ)
    (hik : i * k + k * i = 0) (α β γ δ : K)
    (hv : algebraMap K A α + algebraMap K A β * i + algebraMap K A γ * k
      + algebraMap K A δ * (i * k) = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  have hki : k * i = -(i * k) := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hik
  have hki' : k * i + i * k = 0 := by rw [add_comm]; exact hik
  have hil : i * (i * k) + i * k * i = 0 := by
    calc i * (i * k) + i * k * i = (i * i) * k + i * (k * i) := by noncomm_ring
      _ = (i * i) * k + i * (-(i * k)) := by rw [hki]
      _ = 0 := by noncomm_ring
  have hkl : k * (i * k) + i * k * k = 0 := by
    calc k * (i * k) + i * k * k = (k * i) * k + i * (k * k) := by noncomm_ring
      _ = (-(i * k)) * k + i * (k * k) := by rw [hki]
      _ = 0 := by noncomm_ring
  -- anticommutator with `i`
  have hEi := anti_expand (algebraMap K A α) (algebraMap K A β) (algebraMap K A γ)
    (algebraMap K A δ) i i k (Algebra.commutes α i) (Algebra.commutes β i)
    (Algebra.commutes γ i) (Algebra.commutes δ i)
  rw [hv, hii, hik, hil] at hEi
  simp only [mul_zero, zero_mul, add_zero, zero_add] at hEi
  have E1 : algebraMap K A (2 * α) * i + algebraMap K A (2 * β * d) = 0 := by
    calc _ = 2 * (algebraMap K A α * i)
          + algebraMap K A β * (algebraMap K A d + algebraMap K A d) := by
          simp only [map_mul, map_ofNat]; noncomm_ring
      _ = 0 := hEi.symm
  -- anticommutator with `k`
  have hEk := anti_expand (algebraMap K A α) (algebraMap K A β) (algebraMap K A γ)
    (algebraMap K A δ) k i k (Algebra.commutes α k) (Algebra.commutes β k)
    (Algebra.commutes γ k) (Algebra.commutes δ k)
  rw [hv, hki', hkk, hkl] at hEk
  simp only [mul_zero, zero_mul, add_zero, zero_add] at hEk
  have E2 : algebraMap K A (2 * α) * k + algebraMap K A (2 * γ * Δ) = 0 := by
    calc _ = 2 * (algebraMap K A α * k)
          + algebraMap K A γ * (algebraMap K A Δ + algebraMap K A Δ) := by
          simp only [map_mul, map_ofNat]; noncomm_ring
      _ = 0 := hEk.symm
  obtain ⟨hα2, hβd⟩ := scalar_elim i k d Δ (2 * α) (2 * β * d) hd hΔ hii hkk hki' E1
  obtain ⟨-, hγΔ⟩ := scalar_elim k i Δ d (2 * α) (2 * γ * Δ) hΔ hd hkk hii hik E2
  have hα : α = 0 := by
    rcases mul_eq_zero.mp hα2 with h | h
    · exact absurd h two_ne_zero
    · exact h
  have hβ : β = 0 := by
    rcases mul_eq_zero.mp hβd with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' two_ne_zero
      · exact h'
    · exact absurd h hd
  have hγ : γ = 0 := by
    rcases mul_eq_zero.mp hγΔ with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' two_ne_zero
      · exact h'
    · exact absurd h hΔ
  simp only [hα, hβ, hγ, map_zero, zero_mul, zero_add] at hv
  have hll : (i * k) * (i * k) = algebraMap K A (-(d * Δ)) := by
    calc (i * k) * (i * k) = i * (k * i) * k := by noncomm_ring
      _ = i * (-(i * k)) * k := by rw [hki]
      _ = -((i * i) * (k * k)) := by noncomm_ring
      _ = _ := by rw [hii, hkk, map_neg, map_mul]
  have h6 : algebraMap K A (δ * -(d * Δ)) = 0 := by
    calc algebraMap K A (δ * -(d * Δ)) = algebraMap K A δ * ((i * k) * (i * k)) := by
          rw [map_mul, hll]
      _ = algebraMap K A δ * (i * k) * (i * k) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hv, zero_mul]
  have h7 : δ * -(d * Δ) = 0 := (algebraMap K A).injective (by rw [h6, map_zero])
  have hδ : δ = 0 := by
    rcases mul_eq_zero.mp h7 with h | h
    · exact h
    · exfalso
      rcases mul_eq_zero.mp (neg_eq_zero.mp h) with h' | h'
      · exact hd h'
      · exact hΔ h'
  exact ⟨hα, hβ, hγ, hδ⟩

/- Scope: Section 6 of the manuscript, algebraic part only.
Let `K` be a char-0 field and `A` a nontrivial `K`-algebra.
Assume `i^2 = j^2 = d = x^2 - 4` and `ij + ji = 2c` with `c = 2x - x^2`.
Then `k = (ij - c)/2` satisfies `k^2 = Δ = 3x^2 - x^3 - 4` and `ik + ki = 0`.
If moreover `d, Δ ≠ 0`, then `1, i, k, ik` are `K`-linearly independent.
The identification of `D'` and the ramification analysis are not formalized. -/
theorem mumford_quaternion [Nontrivial A] (x : K) (i j : A)
    (hi : i * i = algebraMap K A (x ^ 2 - 4)) (hj : j * j = algebraMap K A (x ^ 2 - 4))
    (hij : i * j + j * i = algebraMap K A (2 * (2 * x - x ^ 2)))
    (hd : x ^ 2 - 4 ≠ 0) (hΔ : 3 * x ^ 2 - x ^ 3 - 4 ≠ 0) :
    kq x i j * kq x i j = algebraMap K A (3 * x ^ 2 - x ^ 3 - 4) ∧
    i * kq x i j + kq x i j * i = 0 ∧
    ∀ α β γ δ : K, α • (1 : A) + β • i + γ • kq x i j + δ • (i * kq x i j) = 0 →
      α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  refine ⟨k_sq x i j hi hj hij, k_anticomm x i j hi hij, ?_⟩
  intro α β γ δ hv
  simp only [Algebra.smul_def, mul_one] at hv
  exact quat_indep (x ^ 2 - 4) (3 * x ^ 2 - x ^ 3 - 4) hd hΔ i (kq x i j) hi
    (k_sq x i j hi hj hij) (k_anticomm x i j hi hij) α β γ δ hv

end Algebra

end MumfordQuaternion

#print axioms MumfordQuaternion.mumford_quaternion
#print axioms MumfordQuaternion.quat_indep
#print axioms MumfordQuaternion.trivial_ring_counterexample
