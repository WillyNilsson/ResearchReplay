import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ConicCrossings

Affine computations from Section "Many independent classes in characteristic two"
(chart `x = 1`). Characteristic two is encoded by the hypothesis `(2 : F) = 0`.

* `f a y z = (y + a z)^4 + y + (a+1) z + a^4` is the affine equation of `D_a`.
* `paramEquiv`: the zero locus of `f a` is bijectively parametrized by
  `t ↦ (t + a (t^4+t+a^4), t^4+t+a^4)`, with inverse `(y,z) ↦ y + a z`.
* `branch_meet`: at a common zero of two distinct branches,
  `z + (a+b)^3 (z^4+1) = 0`.
* `no_triple_meeting`: no common zero of three distinct branches, assuming only
  that cubing is injective on differences of labels.
* `cube_injective_of_frobenius_fixed`: cubing is injective on elements with
  `x^(2^k) = x`, `k` odd (this argument does not even need characteristic two).

Nothing is claimed about global smoothness or the situation at infinity.
-/

namespace ConicCrossings

variable {F : Type*} [Field F]

/-- Affine equation of the branch with label `a` on the chart `x = 1`. -/
def f (a y z : F) : F := (y + a * z) ^ 4 + y + (a + 1) * z + a ^ 4

/-- The proposed parametrization of the zero locus of `f a`. -/
def param (a t : F) : F × F := (t + a * (t ^ 4 + t + a ^ 4), t ^ 4 + t + a ^ 4)

lemma frob4 (h2 : (2 : F) = 0) (u v : F) : (u + v) ^ 4 = u ^ 4 + v ^ 4 := by
  linear_combination (2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2 + 2 * u * v ^ 3) * h2

lemma param_fst_add (h2 : (2 : F) = 0) (a t : F) :
    (param a t).1 + a * (param a t).2 = t := by
  simp only [param]
  linear_combination (a * (t ^ 4 + t + a ^ 4)) * h2

/-- The parametrization lands in the zero locus. -/
theorem param_mem (h2 : (2 : F) = 0) (a t : F) :
    f a (param a t).1 (param a t).2 = 0 := by
  have hL := param_fst_add h2 a t
  unfold f
  rw [hL]
  simp only [param]
  linear_combination ((1 + a) * (t ^ 4 + t + a ^ 4)) * h2

/-- Every zero of `f a` is the image of `y + a z`. -/
theorem param_of_mem (h2 : (2 : F) = 0) (a y z : F) (hf : f a y z = 0) :
    param a (y + a * z) = (y, z) := by
  have hf' : (y + a * z) ^ 4 + y + (a + 1) * z + a ^ 4 = 0 := hf
  have hz : (y + a * z) ^ 4 + (y + a * z) + a ^ 4 = z := by
    linear_combination hf' - z * h2
  have hy : (y + a * z) + a * ((y + a * z) ^ 4 + (y + a * z) + a ^ 4) = y := by
    linear_combination a * hz + (a * z) * h2
  simp only [param, Prod.mk.injEq]
  exact ⟨hy, hz⟩

/-- Bijection between `F` and the affine zero locus of `f a`. -/
def paramEquiv (h2 : (2 : F) = 0) (a : F) : F ≃ {p : F × F // f a p.1 p.2 = 0} where
  toFun t := ⟨param a t, param_mem h2 a t⟩
  invFun p := p.1.1 + a * p.1.2
  left_inv t := param_fst_add h2 a t
  right_inv := by
    rintro ⟨⟨y, z⟩, hp⟩
    exact Subtype.ext (param_of_mem h2 a y z hp)

-- Scope: the parametrization t ↦ param a t is a bijection onto the zero locus of f a.
theorem param_bijective (h2 : (2 : F) = 0) (a : F) :
    Function.Bijective (fun t : F => (⟨param a t, param_mem h2 a t⟩ :
      {p : F × F // f a p.1 p.2 = 0})) :=
  (paramEquiv h2 a).bijective

-- Scope: at a common affine zero of two distinct branches, z + (a+b)^3 (z^4+1) = 0.
theorem branch_meet (h2 : (2 : F) = 0) {a b y z : F} (hab : a ≠ b)
    (ha : f a y z = 0) (hb : f b y z = 0) :
    z + (a + b) ^ 3 * (z ^ 4 + 1) = 0 := by
  have ha' : (y + a * z) ^ 4 + y + (a + 1) * z + a ^ 4 = 0 := ha
  have hb' : (y + b * z) ^ 4 + y + (b + 1) * z + b ^ 4 = 0 := hb
  have hB : y + b * z = (y + a * z) + (a + b) * z := by
    linear_combination (-(a * z)) * h2
  have h4 : (y + b * z) ^ 4 = (y + a * z) ^ 4 + ((a + b) * z) ^ 4 := by
    rw [hB]
    exact frob4 h2 _ _
  have hab4 : (a + b) ^ 4 = a ^ 4 + b ^ 4 := frob4 h2 a b
  have hsum : a + b ≠ 0 := fun h => hab (by linear_combination h - b * h2)
  have hd : (a + b) * ((a + b) ^ 3 * z ^ 4 + z + (a + b) ^ 3) = 0 := by
    linear_combination ha' + hb' - h4 + hab4 - ((y + a * z) ^ 4 + y + z) * h2
  have h3 := (mul_eq_zero.mp hd).resolve_left hsum
  linear_combination h3

-- Scope: no common affine zero of three distinct branches, assuming cubing is injective
-- on differences of elements of the label set S.
theorem no_triple_meeting (h2 : (2 : F) = 0) (S : Set F)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, ∀ y' ∈ S,
      (x - y) ^ 3 = (x' - y') ^ 3 → x - y = x' - y')
    {a b c : F} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (y z : F) :
    ¬ (f a y z = 0 ∧ f b y z = 0 ∧ f c y z = 0) := by
  rintro ⟨hfa, hfb, hfc⟩
  have e1 := branch_meet h2 hab hfa hfb
  have e2 := branch_meet h2 hac hfa hfc
  have hprod : ((a + b) ^ 3 - (a + c) ^ 3) * (z ^ 4 + 1) = 0 := by
    linear_combination e1 - e2
  rcases mul_eq_zero.mp hprod with h | h
  · have hb' : a - b = a + b := by linear_combination (-b) * h2
    have hc' : a - c = a + c := by linear_combination (-c) * h2
    have hsub : (a - b) ^ 3 = (a - c) ^ 3 := by
      rw [hb', hc']
      linear_combination h
    have hd := hinj a ha b hb a ha c hc hsub
    exact hbc (by linear_combination -hd)
  · have hz : z = 0 := by
      have e := e1
      rw [h, mul_zero, add_zero] at e
      exact e
    rw [hz] at h
    norm_num at h

lemma pow_two_pow_odd {w : F} (hw : w ^ 3 = 1) (m : ℕ) :
    w ^ (2 ^ (2 * m + 1)) = w ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, pow_mul, ih]
    calc (w ^ 2) ^ (2 ^ 2) = (w ^ 3) ^ 2 * w ^ 2 := by ring
      _ = w ^ 2 := by rw [hw]; ring

-- Scope: cubing is injective on {x | x^(2^k) = x} for odd k, in any field
-- (in particular any characteristic-two field, finite or not).
theorem cube_injective_of_frobenius_fixed {k : ℕ} (hk : Odd k) {x y : F}
    (hx : x ^ (2 ^ k) = x) (hy : y ^ (2 ^ k) = y) (h : x ^ 3 = y ^ 3) : x = y := by
  obtain ⟨m, rfl⟩ := hk
  by_cases hx0 : x = 0
  · subst hx0
    have hy3 : y ^ 3 = 0 := by rw [← h]; ring
    rcases eq_or_ne y 0 with h0 | h0
    · exact h0.symm
    · exact absurd hy3 (pow_ne_zero 3 h0)
  · have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
    have hw3 : (y / x) ^ 3 = 1 := by rw [div_pow, ← h, div_self hx3]
    have hwk : (y / x) ^ (2 ^ (2 * m + 1)) = y / x := by rw [div_pow, hx, hy]
    have hsq : (y / x) ^ 2 = y / x := (pow_two_pow_odd hw3 m).symm.trans hwk
    have hw0 : y / x ≠ 0 := by
      intro h0
      rw [h0] at hw3
      norm_num at hw3
    have hm : (y / x) * ((y / x) - 1) = 0 := by linear_combination hsq
    have hw1 : y / x = 1 := by
      rcases mul_eq_zero.mp hm with h' | h'
      · exact absurd h' hw0
      · linear_combination h'
    exact ((div_eq_one_iff_eq hx0).mp hw1).symm

end ConicCrossings

#print axioms ConicCrossings.param_mem
#print axioms ConicCrossings.param_of_mem
#print axioms ConicCrossings.param_bijective
#print axioms ConicCrossings.branch_meet
#print axioms ConicCrossings.no_triple_meeting
#print axioms ConicCrossings.cube_injective_of_frobenius_fixed
