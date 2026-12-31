import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# MQProfileNorm

Finite-case formalization of the norm built from distance profiles
(Section "A norm from distance profiles").

* `X` is a finite type with a real distance `d`.
* Profiles are a family `D p` of pseudometrics with `D p ≤ d`. For every
  pair `x, y` some profile attains `d x y`. In the paper this is
  `D_{δ_x}(x,y) = dd(x,y)`.
* Tests are functions `f` with `|f a - f b| ≤ D p a b`.
* `N₀(λ)` is the supremum of `∑ f λ` over all profiles and tests.
* `N(λ) = max (TV λ / 2) N₀(λ)`.

We prove that `N₀(δ_x - δ_y) = d x y` exactly. The proof gives both the
upper bound for all tests and an explicit witness test `D p (·) y`.

The extra term `TV/2` equals `1` for `x ≠ y`. So the exact formula is
`N(δ_x - δ_y) = max 1 (d x y)`. It equals `d x y` exactly under the
separation condition `1 ≤ d x y`. That condition is the paper's
`dd ≥ 1` off the diagonal.

The Lorentz-norm construction of `D_μ` is not formalized here. Only its
properties listed above are used, as explicit hypotheses. A concrete
instance is given by the trivial profile family `D = d` for any genuine
finite metric.
-/

namespace MQProfileNorm

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Point mass. -/
def delta (x : X) : X → ℝ := fun z => if z = x then 1 else 0

/-- The signed measure `δ_x - δ_y`. -/
def pairMeasure (x y : X) : X → ℝ := fun z => delta x z - delta y z

/-- Pairing of a function with a finitely supported signed measure. -/
def pairing (f lam : X → ℝ) : ℝ := ∑ z, f z * lam z

/-- Total variation. -/
def TV (lam : X → ℝ) : ℝ := ∑ z, |lam z|

/-- `f` is a test function for profile `p`. -/
def IsTest {ι : Type*} (D : ι → X → X → ℝ) (p : ι) (f : X → ℝ) : Prop :=
  ∀ a b, |f a - f b| ≤ D p a b

/-- The set of values whose supremum defines `N₀`. -/
def values {ι : Type*} (D : ι → X → X → ℝ) (lam : X → ℝ) : Set ℝ :=
  {v | ∃ p f, IsTest D p f ∧ v = pairing f lam}

/-- The profile norm `N = max (TV/2) N₀`. -/
noncomputable def N {ι : Type*} (D : ι → X → X → ℝ) (lam : X → ℝ) : ℝ :=
  max (TV lam / 2) (sSup (values D lam))

lemma pairing_pair (f : X → ℝ) (x y : X) :
    pairing f (pairMeasure x y) = f x - f y := by
  simp [pairing, pairMeasure, delta, mul_sub, Finset.sum_sub_distrib, mul_ite]

lemma TV_pair_ne {x y : X} (hxy : x ≠ y) : TV (pairMeasure x y) = 2 := by
  have h : ∀ z, |delta x z - delta y z| = delta x z + delta y z := by
    intro z
    unfold delta
    split_ifs with hx hy
    · exact absurd (hx.symm.trans hy) hxy
    · norm_num
    · norm_num
    · norm_num
  unfold TV pairMeasure
  rw [Finset.sum_congr rfl (fun z _ => h z), Finset.sum_add_distrib]
  norm_num [delta, Finset.sum_ite_eq']

lemma TV_pair_self (x : X) : TV (pairMeasure x x) = 0 := by
  simp [TV, pairMeasure]

/-- Scope: exact value of the profile seminorm on `δ_x - δ_y`.
Every test gives at most `d x y`, and some test attains `d x y`. -/
theorem isGreatest_values_pair {ι : Type*} (D : ι → X → X → ℝ) (d : X → X → ℝ)
    (hD_le : ∀ p a b, D p a b ≤ d a b)
    (hD_symm : ∀ p a b, D p a b = D p b a)
    (hD_tri : ∀ p a b c, D p a c ≤ D p a b + D p b c)
    (hD_zero : ∀ p a, D p a a = 0)
    (hD_att : ∀ x y, ∃ p, D p x y = d x y)
    (x y : X) :
    IsGreatest (values D (pairMeasure x y)) (d x y) := by
  constructor
  · obtain ⟨p, hp⟩ := hD_att x y
    refine ⟨p, fun z => D p z y, ?_, ?_⟩
    · intro a b
      rw [abs_le]
      have h1 := hD_tri p a b y
      have h2 := hD_tri p b a y
      have h3 := hD_symm p a b
      constructor <;> linarith
    · rw [pairing_pair]
      have := hD_zero p y
      show d x y = D p x y - D p y y
      linarith
  · rintro v ⟨p, f, hf, rfl⟩
    rw [pairing_pair]
    have h1 := hf x y
    have h2 := le_abs_self (f x - f y)
    have h3 := hD_le p x y
    linarith

/-- Scope: the full norm on `δ_x - δ_y`, including the `TV/2` term. -/
theorem N_pair_eq_max {ι : Type*} (D : ι → X → X → ℝ) (d : X → X → ℝ)
    (hD_le : ∀ p a b, D p a b ≤ d a b)
    (hD_symm : ∀ p a b, D p a b = D p b a)
    (hD_tri : ∀ p a b c, D p a c ≤ D p a b + D p b c)
    (hD_zero : ∀ p a, D p a a = 0)
    (hD_att : ∀ x y, ∃ p, D p x y = d x y)
    (x y : X) :
    N D (pairMeasure x y) = max (TV (pairMeasure x y) / 2) (d x y) := by
  unfold N
  rw [(isGreatest_values_pair D d hD_le hD_symm hD_tri hD_zero hD_att x y).csSup_eq]

/-- Scope: off the diagonal the norm is exactly `max 1 (d x y)`.
So `N(δ_x - δ_y) = d x y` holds exactly when `1 ≤ d x y`. -/
theorem N_pair_ne {ι : Type*} (D : ι → X → X → ℝ) (d : X → X → ℝ)
    (hD_le : ∀ p a b, D p a b ≤ d a b)
    (hD_symm : ∀ p a b, D p a b = D p b a)
    (hD_tri : ∀ p a b c, D p a c ≤ D p a b + D p b c)
    (hD_zero : ∀ p a, D p a a = 0)
    (hD_att : ∀ x y, ∃ p, D p x y = d x y)
    {x y : X} (hxy : x ≠ y) :
    N D (pairMeasure x y) = max 1 (d x y) := by
  rw [N_pair_eq_max D d hD_le hD_symm hD_tri hD_zero hD_att, TV_pair_ne hxy]
  have : (2 : ℝ) / 2 = 1 := by norm_num
  rw [this]

/-- Scope: exact isometric embedding `x ↦ δ_x`, under separation `1 ≤ d`
off the diagonal. This is the paper's condition `dd ≥ 1`. -/
theorem N_pair_isometric {ι : Type*} (D : ι → X → X → ℝ) (d : X → X → ℝ)
    (hD_le : ∀ p a b, D p a b ≤ d a b)
    (hD_symm : ∀ p a b, D p a b = D p b a)
    (hD_tri : ∀ p a b c, D p a c ≤ D p a b + D p b c)
    (hD_zero : ∀ p a, D p a a = 0)
    (hD_att : ∀ x y, ∃ p, D p x y = d x y)
    (hd_self : ∀ a, d a a = 0)
    (hsep : ∀ a b, a ≠ b → 1 ≤ d a b)
    (x y : X) :
    N D (pairMeasure x y) = d x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [N_pair_eq_max D d hD_le hD_symm hD_tri hD_zero hD_att, TV_pair_self, hd_self]
    norm_num
  · rw [N_pair_ne D d hD_le hD_symm hD_tri hD_zero hD_att hxy]
    exact max_eq_right (hsep x y hxy)

/-- Scope: concrete instance for an arbitrary genuine finite metric `d`,
using the trivial profile family `D = d`. The embedding `x ↦ δ_x` is exactly
isometric when distinct points are at distance at least `1`. -/
theorem metric_profile_isometric (d : X → X → ℝ)
    (hsymm : ∀ a b, d a b = d b a)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hzero : ∀ a, d a a = 0)
    (hsep : ∀ a b, a ≠ b → 1 ≤ d a b)
    (x y : X) :
    N (fun (_ : Unit) => d) (pairMeasure x y) = d x y :=
  N_pair_isometric (fun (_ : Unit) => d) d (fun _ _ _ => le_refl _)
    (fun _ a b => hsymm a b) (fun _ a b c => htri a b c) (fun _ a => hzero a)
    (fun _ _ => ⟨(), rfl⟩) hzero hsep x y

end MQProfileNorm

#print axioms MQProfileNorm.isGreatest_values_pair
#print axioms MQProfileNorm.N_pair_ne
#print axioms MQProfileNorm.N_pair_isometric
#print axioms MQProfileNorm.metric_profile_isometric
