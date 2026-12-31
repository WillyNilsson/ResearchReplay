import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Infinitesimal test (char p).  R is a commutative ring of prime characteristic p,
not assumed reduced.  If every nilpotent of R has (p^n)-th power zero, s^(p^a) = 1
and s = t^(p^n), then s = 1.  The nilpotence of t - 1 is derived from the
Frobenius identity (t - 1)^(p^(n+a)) = t^(p^(n+a)) - 1.
-/

namespace InfinitesimalTest

open Finset

variable {R : Type*} [CommRing R]

lemma le_pow_self (p N : ℕ) (hp : 2 ≤ p) : N ≤ p ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith

-- Scope: the basic infinitesimal test for a single element.
theorem infinitesimal_test (p : ℕ) [Fact p.Prime] [CharP R p] (n a : ℕ)
    (hnil : ∀ x : R, IsNilpotent x → x ^ (p ^ n) = 0)
    (s t : R) (hs : s ^ (p ^ a) = 1) (hst : s = t ^ (p ^ n)) : s = 1 := by
  have h1 : (t - 1) ^ (p ^ (n + a)) = 0 := by
    rw [sub_pow_char_pow, one_pow, pow_add, pow_mul, ← hst, hs, sub_self]
  have h2 : (t - 1) ^ (p ^ n) = 0 := hnil _ ⟨_, h1⟩
  rw [sub_pow_char_pow, one_pow, sub_eq_zero] at h2
  rw [hst, h2]

-- Scope: the test for an arbitrary indexed family of elements.
theorem infinitesimal_test_family (p : ℕ) [Fact p.Prime] [CharP R p] (n a : ℕ)
    (hnil : ∀ x : R, IsNilpotent x → x ^ (p ^ n) = 0)
    {ι : Type*} (s t : ι → R) (hs : ∀ i, s i ^ (p ^ a) = 1)
    (hst : ∀ i, s i = t i ^ (p ^ n)) : ∀ i, s i = 1 := fun i =>
  infinitesimal_test p n a hnil (s i) (t i) (hs i) (hst i)

-- Scope: given a uniform threshold b (nilpotents have (p^b)-th power zero),
-- the test holds for every n ≥ b and every family.
theorem infinitesimal_test_uniform (p : ℕ) [Fact p.Prime] [CharP R p] (a b : ℕ)
    (hnil : ∀ x : R, IsNilpotent x → x ^ (p ^ b) = 0) :
    ∀ n, b ≤ n → ∀ {ι : Type*} (s t : ι → R), (∀ i, s i ^ (p ^ a) = 1) →
      (∀ i, s i = t i ^ (p ^ n)) → ∀ i, s i = 1 := by
  intro n hn ι s t hs hst
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hnil' : ∀ x : R, IsNilpotent x → x ^ (p ^ n) = 0 := fun x hx =>
    pow_eq_zero_of_le (Nat.pow_le_pow_right hp hn) (hnil x hx)
  exact infinitesimal_test_family p n a hnil' s t hs hst

lemma bound_to_p_pow (p : ℕ) (hp : 2 ≤ p) (N : ℕ)
    (h : ∀ x : R, IsNilpotent x → x ^ N = 0) :
    ∃ b, ∀ x : R, IsNilpotent x → x ^ (p ^ b) = 0 :=
  ⟨N, fun x hx => pow_eq_zero_of_le (le_pow_self p N hp) (h x hx)⟩

-- Scope: if the nilradical is nilpotent of index k (stated elementwise: every
-- product of k nilpotents vanishes), a uniform threshold b exists.
theorem threshold_of_nilradical_nilpotent (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hprod : ∀ x : Fin k → R, (∀ i, IsNilpotent (x i)) → ∏ i, x i = 0) :
    ∃ b, ∀ x : R, IsNilpotent x → x ^ (p ^ b) = 0 := by
  apply bound_to_p_pow p (Fact.out : p.Prime).two_le k
  intro x hx
  have := hprod (fun _ => x) (fun _ => hx)
  simpa [Finset.prod_const] using this

lemma sum_nilpotent_bound {ι : Type*} (g : ι → R) (hg : ∀ i, IsNilpotent (g i))
    (S : Finset ι) : ∃ N, ∀ r : ι → R, (∑ i ∈ S, r i * g i) ^ N = 0 := by
  classical
  refine Finset.induction_on S ?_ ?_
  · exact ⟨1, fun r => by simp⟩
  · intro i S hi ih
    obtain ⟨N, hN⟩ := ih
    obtain ⟨k, hk⟩ := hg i
    refine ⟨N + k, fun r => ?_⟩
    rw [Finset.sum_insert hi, add_pow]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hmk : m < k
    · have : (∑ j ∈ S, r j * g j) ^ (N + k - m) = 0 :=
        pow_eq_zero_of_le (by omega) (hN r)
      rw [this]; simp
    · have : (r i * g i) ^ m = 0 := by
        rw [mul_pow, pow_eq_zero_of_le (by omega) hk, mul_zero]
      rw [this]; simp

-- Scope: if the nilpotents are generated (as an ideal, i.e. as R-linear
-- combinations) by a finite family of nilpotents, a uniform threshold exists.
theorem threshold_of_finite_generators (p : ℕ) [Fact p.Prime]
    {ι : Type*} [Fintype ι] (g : ι → R) (hg : ∀ i, IsNilpotent (g i))
    (hgen : ∀ x : R, IsNilpotent x → ∃ r : ι → R, x = ∑ i, r i * g i) :
    ∃ b, ∀ x : R, IsNilpotent x → x ^ (p ^ b) = 0 := by
  obtain ⟨N, hN⟩ := sum_nilpotent_bound g hg Finset.univ
  apply bound_to_p_pow p (Fact.out : p.Prime).two_le N
  intro x hx
  obtain ⟨r, rfl⟩ := hgen x hx
  exact hN r

-- Scope: full test with finitely many nilpotent generators of the nilradical:
-- there is b such that for all n ≥ b the test holds for any family.
theorem infinitesimal_test_of_finite_generators (p : ℕ) [Fact p.Prime] [CharP R p]
    {ι : Type*} [Fintype ι] (g : ι → R) (hg : ∀ i, IsNilpotent (g i))
    (hgen : ∀ x : R, IsNilpotent x → ∃ r : ι → R, x = ∑ i, r i * g i) (a : ℕ) :
    ∃ b, ∀ n, b ≤ n → ∀ {κ : Type*} (s t : κ → R), (∀ i, s i ^ (p ^ a) = 1) →
      (∀ i, s i = t i ^ (p ^ n)) → ∀ i, s i = 1 := by
  obtain ⟨b, hb⟩ := threshold_of_finite_generators p g hg hgen
  exact ⟨b, infinitesimal_test_uniform p a b hb⟩

end InfinitesimalTest

#print axioms InfinitesimalTest.infinitesimal_test
#print axioms InfinitesimalTest.infinitesimal_test_family
#print axioms InfinitesimalTest.infinitesimal_test_uniform
#print axioms InfinitesimalTest.threshold_of_nilradical_nilpotent
#print axioms InfinitesimalTest.threshold_of_finite_generators
#print axioms InfinitesimalTest.infinitesimal_test_of_finite_generators
