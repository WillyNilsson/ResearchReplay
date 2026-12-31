import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Algebraic core of the "movement" argument (Section 6 of the manuscript), without Hodge theory.

* `no_common_eigenvector`: if `i k` are endomorphisms of a vector space over a
  characteristic-zero field with `i*i = d•1`, `k*k = Δ•1`, `d, Δ ≠ 0` and `i*k + k*i = 0`,
  then `i` and `k` have no common eigenvector (equivalently no common invariant line,
  `no_common_invariant_line`). The dimension-two hypothesis is not even needed.
* `common_eigen_transfer`: a common eigenvector of the normalized twists `a, b` is a common
  eigenvector of `i = 2a - x`, `k = (i j - (2x - x^2))/2` with `j = 2b - x`.
* `twists_no_common_eigenvector`: hence `a, b` have no common eigenvector.
No simplicity of the algebra is assumed.
-/

namespace MumfordPeriodPair

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem eig_sq {T : Module.End F V} {c α : F} {v : V} (hv : v ≠ 0)
    (hT : T * T = c • 1) (h : T v = α • v) : α * α = c := by
  have e : (T * T) v = (α * α) • v := by
    show T (T v) = _
    rw [h, map_smul, h, smul_smul]
  rw [hT] at e
  have e' : (c • (1 : Module.End F V)) v = c • v := rfl
  rw [e'] at e
  have : (c - α * α) • v = 0 := by rw [sub_smul, e, sub_self]
  rcases smul_eq_zero.mp this with h0 | h0
  · exact (sub_eq_zero.mp h0).symm
  · exact absurd h0 hv

-- Scope: anticommuting endomorphisms with nonzero scalar squares have no common eigenvector.
theorem no_common_eigenvector [CharZero F] (i k : Module.End F V) (d Δ : F)
    (hd : d ≠ 0) (hΔ : Δ ≠ 0) (hi2 : i * i = d • 1) (hk2 : k * k = Δ • 1)
    (hik : i * k + k * i = 0) :
    ¬ ∃ v : V, v ≠ 0 ∧ ∃ α β : F, i v = α • v ∧ k v = β • v := by
  rintro ⟨v, hv, α, β, hi, hk⟩
  have hsum : (i * k + k * i) v = ((β * α) + (α * β)) • v := by
    show i (k v) + k (i v) = _
    rw [hk, map_smul, hi, map_smul, hk, smul_smul, smul_smul, add_smul]
  rw [hik] at hsum
  have h0 : (0 : Module.End F V) v = 0 := rfl
  rw [h0] at hsum
  rcases smul_eq_zero.mp hsum.symm with h | h
  · have hab : α * β = 0 := by
      have : (2 : F) * (α * β) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h2 | h2
      · exact absurd h2 two_ne_zero
      · exact h2
    have ha := eig_sq hv hi2 hi
    have hb := eig_sq hv hk2 hk
    apply mul_ne_zero hd hΔ
    rw [← ha, ← hb]
    linear_combination (α * β) * hab
  · exact hv h

-- Scope: same statement phrased as absence of a common invariant line `span {v}`.
theorem no_common_invariant_line [CharZero F] (i k : Module.End F V) (d Δ : F)
    (hd : d ≠ 0) (hΔ : Δ ≠ 0) (hi2 : i * i = d • 1) (hk2 : k * k = Δ • 1)
    (hik : i * k + k * i = 0) :
    ¬ ∃ v : V, v ≠ 0 ∧ i v ∈ Submodule.span F {v} ∧ k v ∈ Submodule.span F {v} := by
  rintro ⟨v, hv, hi, hk⟩
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hi
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp hk
  exact no_common_eigenvector i k d Δ hd hΔ hi2 hk2 hik ⟨v, hv, α, β, hα.symm, hβ.symm⟩

/-- `i = 2a - x I` (and `j = 2b - x I`). -/
def iOf (a : Module.End F V) (x : F) : Module.End F V := (2 : F) • a - x • 1

/-- `k = (i j - (2x - x^2) I)/2`. -/
def kOf (a b : Module.End F V) (x : F) : Module.End F V :=
  (1 / 2 : F) • (iOf a x * iOf b x - (2 * x - x ^ 2) • 1)

theorem iOf_apply (a : Module.End F V) (x l : F) (v : V) (ha : a v = l • v) :
    iOf a x v = (2 * l - x) • v := by
  show (2 : F) • a v - x • v = _
  rw [ha, smul_smul, sub_smul]

theorem k_apply (i j : Module.End F V) (c p q : F) (v : V)
    (hi : i v = p • v) (hj : j v = q • v) :
    ((1 / 2 : F) • (i * j - c • 1)) v = ((1 / 2 : F) * (p * q - c)) • v := by
  show (1 / 2 : F) • (i (j v) - c • v) = _
  rw [hj, map_smul, hi, smul_smul, mul_comm q p, ← sub_smul, smul_smul]

-- Scope: a common eigenvector of the twists a, b is a common eigenvector of i, k.
theorem common_eigen_transfer (a b : Module.End F V) (x l m : F) (v : V)
    (ha : a v = l • v) (hb : b v = m • v) :
    iOf a x v = (2 * l - x) • v ∧
    kOf a b x v = ((1 / 2 : F) * ((2 * l - x) * (2 * m - x) - (2 * x - x ^ 2))) • v :=
  ⟨iOf_apply a x l v ha,
   k_apply (iOf a x) (iOf b x) (2 * x - x ^ 2) _ _ v
     (iOf_apply a x l v ha) (iOf_apply b x m v hb)⟩

-- Scope: under the quaternion relations for i, k built from a, b, the twists a, b have
-- no common eigenvector.
theorem twists_no_common_eigenvector [CharZero F] (a b : Module.End F V) (x d Δ : F)
    (hd : d ≠ 0) (hΔ : Δ ≠ 0)
    (hi2 : iOf a x * iOf a x = d • 1) (hk2 : kOf a b x * kOf a b x = Δ • 1)
    (hik : iOf a x * kOf a b x + kOf a b x * iOf a x = 0) :
    ¬ ∃ v : V, v ≠ 0 ∧ ∃ l m : F, a v = l • v ∧ b v = m • v := by
  rintro ⟨v, hv, l, m, ha, hb⟩
  obtain ⟨h1, h2⟩ := common_eigen_transfer a b x l m v ha hb
  exact no_common_eigenvector (iOf a x) (kOf a b x) d Δ hd hΔ hi2 hk2 hik
    ⟨v, hv, _, _, h1, h2⟩

end MumfordPeriodPair

#print axioms MumfordPeriodPair.no_common_eigenvector
#print axioms MumfordPeriodPair.no_common_invariant_line
#print axioms MumfordPeriodPair.common_eigen_transfer
#print axioms MumfordPeriodPair.twists_no_common_eigenvector
