-- MQNoise: product (retention) noise on concrete finite weighted product draws.
--
-- Manuscript statement (Section "Approximation by positive retention rates"):
-- Fix the group size. The noise copies each site's draw with probability t and
-- otherwise redraws it from its conditional law. It has eigenvalue t^l on
-- products of centered functions on l sites, with constants on the other
-- sites. If the group size is copied with probability t (Bernoulli B_i), and
-- the whole group is otherwise resampled, then:
--  * the eigenvalue is t on centered functions of the size;
--  * the eigenvalue is t^(l+1) on nonempty degree-l products at fixed size.
--
-- Formalized here, with concrete finite weighted spaces and explicit kernels:
--  * `retain_centered_prod`: the site-level copy/fresh noise acts by t^|A| on
--    ∏_i f_i(x_i). Here f_i is centered for i ∈ A and f_i ≡ 1 for i ∉ A.
--  * `group_centered_prod`: the group noise acts by t^(|A|+1) for nonempty A.
--    The group noise copies the size w.p. t, else resamples size and sites.
--    This covers both the copied-size and the fresh-size cases.
--  * `group_size_only`: the group noise acts by t on a centered function of
--    the size.
--
-- Modelling conventions:
--  * Sizes are modelled by potential sites `Fin m` with size-dependent laws.
--    Absent sites carry dummy draws.
--  * The identities hold for every real t.
--  * The weights are only required to sum to one.
--
-- Remaining (not formalized):
--  * tensoring the decompositions across groups;
--  * the Vandermonde cancellation in A_t;
--  * the norm bounds ‖A_t - R_0‖ ≤ C_r t^r.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MQNoise

open Finset

/-- One-site kernel: copy with probability `t`, else draw fresh from `p`. -/
def siteKer {β : Type*} [DecidableEq β] (t : ℝ) (p : β → ℝ) (a b : β) : ℝ :=
  t * (if a = b then 1 else 0) + (1 - t) * p b

variable {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Site-level retention operator on functions of all potential sites. -/
def retain (t : ℝ) (p : ∀ i, α i → ℝ) (F : (∀ i, α i) → ℝ) (x : ∀ i, α i) : ℝ :=
  ∑ y : (∀ i, α i), (∏ i, siteKer t (p i) (x i) (y i)) * F y

/-- Expectation under the product law. -/
def expect (p : ∀ i, α i → ℝ) (F : (∀ i, α i) → ℝ) : ℝ :=
  ∑ y : (∀ i, α i), (∏ i, p i (y i)) * F y

/-- Product of one factor per site. -/
def prodFn (f : ∀ i, α i → ℝ) (y : ∀ i, α i) : ℝ := ∏ i, f i (y i)

/-- Group retention: copy size w.p. `t` and apply site noise, else resample all. -/
def groupRetain {ν : Type*} [Fintype ν] (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ)
    (F : ν × (∀ i, α i) → ℝ) (z : ν × (∀ i, α i)) : ℝ :=
  t * retain t (p z.1) (fun y => F (z.1, y)) z.2
    + (1 - t) * ∑ n, q n * expect (p n) (fun y => F (n, y))

theorem site_apply {β : Type*} [Fintype β] [DecidableEq β] (t : ℝ) (p : β → ℝ) (a : β)
    (f : β → ℝ) :
    ∑ b, siteKer t p a b * f b = t * f a + (1 - t) * ∑ b, p b * f b := by
  unfold siteKer
  have h1 : ∀ b, (t * (if a = b then (1:ℝ) else 0) + (1 - t) * p b) * f b
      = (if a = b then t * f a else 0) + (1 - t) * (p b * f b) := by
    intro b
    by_cases h : a = b
    · rw [if_pos h, if_pos h, h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ a), ← Finset.mul_sum]

theorem kernel_prod (K f : ∀ i, α i → ℝ) :
    ∑ y : (∀ i, α i), (∏ i, K i (y i)) * ∏ i, f i (y i) = ∏ i, ∑ b, K i b * f i b := by
  calc ∑ y : (∀ i, α i), (∏ i, K i (y i)) * ∏ i, f i (y i)
      = ∑ y : (∀ i, α i), ∏ i, (K i (y i) * f i (y i)) :=
        Finset.sum_congr rfl (fun y _ => (Finset.prod_mul_distrib).symm)
    _ = ∏ i, ∑ b, K i b * f i b :=
        (Fintype.prod_sum (fun i (b : α i) => K i b * f i b)).symm

theorem retain_prodFn (t : ℝ) (p f : ∀ i, α i → ℝ) (x : ∀ i, α i) :
    retain t p (prodFn f) x = ∏ i, (t * f i (x i) + (1 - t) * ∑ b, p i b * f i b) := by
  unfold retain prodFn
  exact (kernel_prod (fun i b => siteKer t (p i) (x i) b) f).trans
    (Finset.prod_congr rfl (fun i _ => site_apply t (p i) (x i) (f i)))

theorem expect_prodFn (p f : ∀ i, α i → ℝ) :
    expect p (prodFn f) = ∏ i, ∑ b, p i b * f i b := by
  unfold expect prodFn
  exact kernel_prod p f

theorem retain_smul (t c : ℝ) (p : ∀ i, α i → ℝ) (G : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    retain t p (fun y => c * G y) x = c * retain t p G x := by
  unfold retain
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => by ring)

theorem expect_smul (c : ℝ) (p : ∀ i, α i → ℝ) (G : (∀ i, α i) → ℝ) :
    expect p (fun y => c * G y) = c * expect p G := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => by ring)

/-- Main site-level eigenvalue statement: retention acts by `t ^ |A|`. -/
theorem retain_centered_prod (t : ℝ) (p f : ∀ i, α i → ℝ) (x : ∀ i, α i)
    (hp : ∀ i, ∑ b, p i b = 1) (A : Finset (Fin m))
    (hcent : ∀ i ∈ A, ∑ b, p i b * f i b = 0)
    (hone : ∀ i, i ∉ A → ∀ b, f i b = 1) :
    retain t p (prodFn f) x = t ^ A.card * prodFn f x := by
  rw [retain_prodFn]
  unfold prodFn
  have hfac : ∀ i, t * f i (x i) + (1 - t) * ∑ b, p i b * f i b
      = (if i ∈ A then t else 1) * f i (x i) := by
    intro i
    by_cases hi : i ∈ A
    · rw [hcent i hi, if_pos hi]; ring
    · have h1 : ∑ b, p i b * f i b = 1 := by
        rw [← hp i]
        exact Finset.sum_congr rfl (fun b _ => by rw [hone i hi b, mul_one])
      rw [h1, if_neg hi, hone i hi (x i)]; ring
  rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem expect_const (p : ∀ i, α i → ℝ) (hp : ∀ i, ∑ b, p i b = 1) (c : ℝ) :
    expect p (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul]
  have h := kernel_prod p (fun _ _ => (1:ℝ))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h, Finset.prod_congr rfl (fun i _ => hp i), Finset.prod_const_one, one_mul]

theorem retain_const (t : ℝ) (p : ∀ i, α i → ℝ) (x : ∀ i, α i)
    (hp : ∀ i, ∑ b, p i b = 1) (c : ℝ) :
    retain t p (fun _ => c) x = c := by
  have h1 : (fun _ : (∀ i, α i) => c) = fun y => c * prodFn (fun _ _ => (1:ℝ)) y := by
    funext y; simp only [prodFn, Finset.prod_const_one, mul_one]
  rw [h1, retain_smul, retain_prodFn]
  have h2 : ∀ i, t * (1:ℝ) + (1 - t) * ∑ b, p i b * 1 = 1 := by
    intro i; simp only [mul_one]; rw [hp i]; ring
  rw [Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_const_one, mul_one]

/-- Copied-size case plus fresh resampling: eigenvalue `t ^ (|A| + 1)`. -/
theorem group_centered_prod {ν : Type*} [Fintype ν] (t : ℝ) (q : ν → ℝ)
    (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ) (f : ν → ∀ i, α i → ℝ)
    (A : Finset (Fin m)) (hA : A.Nonempty)
    (hp : ∀ n i, ∑ b, p n i b = 1)
    (hcent : ∀ n, ∀ i ∈ A, ∑ b, p n i b * f n i b = 0)
    (hone : ∀ n i, i ∉ A → ∀ b, f n i b = 1) (z : ν × (∀ i, α i)) :
    groupRetain t q p (fun w => g w.1 * prodFn (f w.1) w.2) z
      = t ^ (A.card + 1) * (g z.1 * prodFn (f z.1) z.2) := by
  unfold groupRetain
  dsimp only
  have hfresh : ∀ n, expect (p n) (fun y => g n * prodFn (f n) y) = 0 := by
    intro n
    rw [expect_smul, expect_prodFn]
    obtain ⟨i0, hi0⟩ := hA
    rw [Finset.prod_eq_zero (Finset.mem_univ i0) (hcent n i0 hi0), mul_zero]
  have hs : ∑ n, q n * expect (p n) (fun y => g n * prodFn (f n) y) = 0 :=
    Finset.sum_eq_zero (fun n _ => by rw [hfresh n, mul_zero])
  rw [hs, retain_smul,
    retain_centered_prod t (p z.1) (f z.1) z.2 (hp z.1) A (hcent z.1) (hone z.1)]
  ring

/-- Centered function of the size alone: eigenvalue `t`. -/
theorem group_size_only {ν : Type*} [Fintype ν] (t : ℝ) (q : ν → ℝ)
    (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ)
    (hp : ∀ n i, ∑ b, p n i b = 1) (hq : ∑ n, q n * g n = 0)
    (z : ν × (∀ i, α i)) :
    groupRetain t q p (fun w => g w.1) z = t * g z.1 := by
  unfold groupRetain
  dsimp only
  have h2 : ∑ n, q n * expect (p n) (fun _ => g n) = 0 := by
    rw [← hq]
    exact Finset.sum_congr rfl (fun n _ => by rw [expect_const (p n) (hp n)])
  rw [retain_const t (p z.1) z.2 (hp z.1), h2]
  ring

end MQNoise

#print axioms MQNoise.site_apply
#print axioms MQNoise.kernel_prod
#print axioms MQNoise.retain_centered_prod
#print axioms MQNoise.retain_const
#print axioms MQNoise.expect_const
#print axioms MQNoise.group_centered_prod
#print axioms MQNoise.group_size_only
