/-
  MQSpectrum: the two-level resampling (spectral) decomposition of a single group.

  Manuscript statement (Section "Approximation by positive retention rates").
  Fix one group. Its size N has law q. Given N = n, the potential sites carry
  independent draws X_i with laws p_{n,i}. The group noise works as follows.
  With probability t the size is copied and every site keeps its draw with
  probability t, otherwise redrawing it from p_{n,i}. With probability 1 - t
  the whole group is resampled. The manuscript says the eigenvalues are
    1         on constants,
    t         on centered functions of the size,
    t^(l+1)   on nonempty degree-l products at fixed size.
  It also says these orthogonal decompositions tensor across groups.

  Formalized here, for functions of the product form
      F(n, y) = g(n) * prod_i f_{n,i}(y_i).
  The general (non-product) case is not formalized; see "Remaining" below.
  * Centered projection products.
      `siteFac` splits each site factor as f = (f - E f) + E f.
      `component A` is the product g(n) * prod_{i in A}(f - E f) * prod_{i not in A} E f.
  * Site-level sum identity (`prod_decomp`):
      F = sum over all subsets A of component A.
  * Two-level sum identity (`two_level_sum`):
      F = level0 + level1 + sum over nonempty A of component A.
    Here level0 = E_q[component ∅] is a constant, and
    level1 = component ∅ - level0 is a centered function of the size.
  * Orthogonality in L_2 of the joint law q(n) prod_i p_{n,i}(y_i):
      `component_orth`:       component A ⟂ component B for A ≠ B;
      `component_orth_size`:  component A ⟂ every function of the size, for nonempty A;
      `level0_orth_level1`,
      `level0_orth_component`,
      `level1_orth_component`.
  * Spectral action of the group noise:
      `groupRetain_const`:     eigenvalue 1 on constants;
      `groupRetain_level1`:    eigenvalue t on level1;
      `groupRetain_component`: eigenvalue t^(|A|+1) on component A, for nonempty A.
    These reuse MQNoise.
  * Linearity of the group noise: `groupRetain_add`, `groupRetain_sum`.
  * Main theorem (`groupRetain_spectral`):
      R_t F = level0 + t * level1 + sum over nonempty A of t^(|A|+1) * component A.
    This is the exact polynomial-in-t representation for one group.

  Remaining (not formalized):
  * general (non-product) functions, via linear spans of products;
  * tensoring across several groups and the tested-site conditioning;
  * the Vandermonde cancellation and the bounds ‖A_t - R_0‖ ≤ C_r t^r;
  * the interpolation step.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MQNoise

namespace MQSpectrum

variable {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
variable {ν : Type*} [Fintype ν]

/-- Site mean `E_{p_i}[f_i]`. -/
def siteMean (pn fn : ∀ i, α i → ℝ) (i : Fin m) : ℝ := ∑ b, pn i b * fn i b

/-- Centered-projection site factor: centered part on `A`, mean off `A`. -/
def siteFac (p : ν → ∀ i, α i → ℝ) (f : ν → ∀ i, α i → ℝ) (A : Finset (Fin m))
    (n : ν) (i : Fin m) (b : α i) : ℝ :=
  if i ∈ A then f n i b - siteMean (p n) (f n) i else siteMean (p n) (f n) i

/-- The component of `g(n) ∏ f_{n,i}(y_i)` indexed by `A`. -/
def component (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ) (f : ν → ∀ i, α i → ℝ)
    (A : Finset (Fin m)) (z : ν × (∀ i, α i)) : ℝ :=
  g z.1 * MQNoise.prodFn (siteFac p f A z.1) z.2

/-- Centered factor on `A`, one off `A`. -/
def cfac (p : ν → ∀ i, α i → ℝ) (f : ν → ∀ i, α i → ℝ) (A : Finset (Fin m))
    (n : ν) (i : Fin m) (b : α i) : ℝ :=
  if i ∈ A then f n i b - siteMean (p n) (f n) i else 1

/-- Size-dependent coefficient collecting the means off `A`. -/
def compCoef (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ) (f : ν → ∀ i, α i → ℝ)
    (A : Finset (Fin m)) (n : ν) : ℝ :=
  g n * ∏ i, (if i ∈ A then (1:ℝ) else siteMean (p n) (f n) i)

/-- The size function `E[F | N = n]`. -/
def sizeFn (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ) (f : ν → ∀ i, α i → ℝ) (n : ν) : ℝ :=
  g n * ∏ i, siteMean (p n) (f n) i

/-- Level 0: the total mean. -/
def sizeMean (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ) (f : ν → ∀ i, α i → ℝ) : ℝ :=
  ∑ n, q n * sizeFn p g f n

/-- Level 1: centered function of the size. -/
def level1 (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ) (f : ν → ∀ i, α i → ℝ)
    (z : ν × (∀ i, α i)) : ℝ :=
  sizeFn p g f z.1 - sizeMean q p g f

/-- Joint expectation under `q(n) ∏ p_{n,i}(y_i)`. -/
def jointE (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (F : ν × (∀ i, α i) → ℝ) : ℝ :=
  ∑ n, q n * MQNoise.expect (p n) (fun y => F (n, y))

/-- L_2 inner product of the joint law. -/
def jointInner (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (F G : ν × (∀ i, α i) → ℝ) : ℝ :=
  jointE q p (fun z => F z * G z)

theorem siteFac_cent (p : ν → ∀ i, α i → ℝ) (f : ν → ∀ i, α i → ℝ)
    (hp : ∀ n i, ∑ b, p n i b = 1) (A : Finset (Fin m)) (n : ν) (i : Fin m) (hi : i ∈ A) :
    ∑ b, p n i b * siteFac p f A n i b = 0 := by
  have h1 : ∀ b, p n i b * siteFac p f A n i b
      = p n i b * f n i b - siteMean (p n) (f n) i * p n i b := by
    intro b; unfold siteFac; rw [if_pos hi]; ring
  rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_sub_distrib, ← Finset.mul_sum, hp n i]
  unfold siteMean; ring

theorem cross_zero (p : ν → ∀ i, α i → ℝ) (f : ν → ∀ i, α i → ℝ)
    (hp : ∀ n i, ∑ b, p n i b = 1) (A B : Finset (Fin m)) (n : ν) (i : Fin m)
    (hA : i ∈ A) (hB : i ∉ B) :
    ∑ b, p n i b * (siteFac p f A n i b * siteFac p f B n i b) = 0 := by
  have h1 : ∀ b, p n i b * (siteFac p f A n i b * siteFac p f B n i b)
      = siteMean (p n) (f n) i * (p n i b * f n i b)
        - siteMean (p n) (f n) i * siteMean (p n) (f n) i * p n i b := by
    intro b; unfold siteFac; rw [if_pos hA, if_neg hB]; ring
  rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hp n i]
  unfold siteMean; ring

theorem exists_mem_diff (A B : Finset (Fin m)) (h : A ≠ B) :
    ∃ i, (i ∈ A ∧ i ∉ B) ∨ (i ∉ A ∧ i ∈ B) :=
  Classical.byContradiction (fun hne => h (Finset.ext (fun i =>
    ⟨fun hA => Classical.byContradiction (fun hB => hne ⟨i, Or.inl ⟨hA, hB⟩⟩),
     fun hB => Classical.byContradiction (fun hA => hne ⟨i, Or.inr ⟨hA, hB⟩⟩)⟩)))

/-- Orthogonality of distinct site components. -/
theorem component_orth (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ)
    (f : ν → ∀ i, α i → ℝ) (hp : ∀ n i, ∑ b, p n i b = 1)
    (A B : Finset (Fin m)) (hAB : A ≠ B) :
    jointInner q p (component p g f A) (component p g f B) = 0 := by
  simp only [jointInner, jointE]
  apply Finset.sum_eq_zero
  intro n _
  obtain ⟨i, hi⟩ := exists_mem_diff A B hAB
  have hzero : ∑ b, p n i b * (siteFac p f A n i b * siteFac p f B n i b) = 0 := by
    rcases hi with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact cross_zero p f hp A B n i hA hB
    · have hsw : ∑ b, p n i b * (siteFac p f A n i b * siteFac p f B n i b)
          = ∑ b, p n i b * (siteFac p f B n i b * siteFac p f A n i b) :=
        Finset.sum_congr rfl (fun b _ => by rw [mul_comm (siteFac p f A n i b)])
      rw [hsw]
      exact cross_zero p f hp B A n i hB hA
  have hfun : (fun y => component p g f A (n, y) * component p g f B (n, y))
      = fun y => (g n * g n) *
          MQNoise.prodFn (fun j b => siteFac p f A n j b * siteFac p f B n j b) y := by
    funext y
    simp only [component, MQNoise.prodFn]
    rw [Finset.prod_mul_distrib]
    ring
  have key : q n * MQNoise.expect (p n)
      (fun y => component p g f A (n, y) * component p g f B (n, y)) = 0 := by
    rw [hfun, MQNoise.expect_smul, MQNoise.expect_prodFn,
      Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero, mul_zero]
  exact key

/-- Nonempty components are orthogonal to every function of the size. -/
theorem component_orth_size (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ)
    (f : ν → ∀ i, α i → ℝ) (hp : ∀ n i, ∑ b, p n i b = 1)
    (A : Finset (Fin m)) (hA : A.Nonempty) (φ : ν → ℝ) :
    jointInner q p (component p g f A) (fun z => φ z.1) = 0 := by
  simp only [jointInner, jointE]
  apply Finset.sum_eq_zero
  intro n _
  obtain ⟨i, hi⟩ := hA
  have hfun : (fun y => component p g f A (n, y) * φ n)
      = fun y => (g n * φ n) * MQNoise.prodFn (siteFac p f A n) y := by
    funext y
    simp only [component]
    ring
  have key : q n * MQNoise.expect (p n) (fun y => component p g f A (n, y) * φ n) = 0 := by
    rw [hfun, MQNoise.expect_smul, MQNoise.expect_prodFn,
      Finset.prod_eq_zero (Finset.mem_univ i) (siteFac_cent p f hp A n i hi),
      mul_zero, mul_zero]
  exact key

/-- The constant level is orthogonal to the centered size level. -/
theorem level0_orth_level1 (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ)
    (f : ν → ∀ i, α i → ℝ) (hp : ∀ n i, ∑ b, p n i b = 1) (hq : ∑ n, q n = 1) :
    jointInner q p (fun _ => sizeMean q p g f) (level1 q p g f) = 0 := by
  have h : ∀ n, q n * MQNoise.expect (p n)
      (fun y => sizeMean q p g f * level1 q p g f (n, y))
      = sizeMean q p g f * (q n * sizeFn p g f n)
        - sizeMean q p g f * sizeMean q p g f * q n := by
    intro n
    have e := MQNoise.expect_const (p n) (hp n)
      (sizeMean q p g f * (sizeFn p g f n - sizeMean q p g f))
    show q n * MQNoise.expect (p n)
      (fun _ => sizeMean q p g f * (sizeFn p g f n - sizeMean q p g f)) = _
    rw [e]; ring
  have hsum : ∑ n, q n * MQNoise.expect (p n)
      (fun y => sizeMean q p g f * level1 q p g f (n, y)) = 0 := by
    rw [Finset.sum_congr rfl (fun n _ => h n), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hq]
    unfold sizeMean; ring
  simp only [jointInner, jointE]
  exact hsum

theorem level0_orth_component (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ)
    (f : ν → ∀ i, α i → ℝ) (hp : ∀ n i, ∑ b, p n i b = 1)
    (A : Finset (Fin m)) (hA : A.Nonempty) :
    jointInner q p (component p g f A) (fun _ => sizeMean q p g f) = 0 :=
  component_orth_size q p g f hp A hA (fun _ => sizeMean q p g f)

theorem level1_orth_component (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ)
    (f : ν → ∀ i, α i → ℝ) (hp : ∀ n i, ∑ b, p n i b = 1)
    (A : Finset (Fin m)) (hA : A.Nonempty) :
    jointInner q p (component p g f A) (level1 q p g f) = 0 :=
  component_orth_size q p g f hp A hA (fun n => sizeFn p g f n - sizeMean q p g f)

/-- Site-level sum identity: the product is the sum of all its components. -/
theorem prod_decomp (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ) (f : ν → ∀ i, α i → ℝ)
    (z : ν × (∀ i, α i)) :
    g z.1 * MQNoise.prodFn (f z.1) z.2
      = ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset, component p g f A z := by
  simp only [component, MQNoise.prodFn]
  rw [← Finset.mul_sum]
  congr 1
  have hsplit : ∀ i, f z.1 i (z.2 i)
      = (f z.1 i (z.2 i) - siteMean (p z.1) (f z.1) i) + siteMean (p z.1) (f z.1) i :=
    fun i => by ring
  rw [Finset.prod_congr rfl (fun i _ => hsplit i), Finset.prod_add]
  apply Finset.sum_congr rfl
  intro A _
  have hpw : ∏ i, siteFac p f A z.1 i (z.2 i)
      = ∏ i, A.piecewise (fun i => f z.1 i (z.2 i) - siteMean (p z.1) (f z.1) i)
          (fun i => siteMean (p z.1) (f z.1) i) i := rfl
  rw [hpw, Finset.prod_piecewise, Finset.univ_inter]

theorem component_empty (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ) (f : ν → ∀ i, α i → ℝ)
    (z : ν × (∀ i, α i)) :
    component p g f ∅ z = sizeFn p g f z.1 := by
  have h : ∀ i, siteFac p f ∅ z.1 i (z.2 i) = siteMean (p z.1) (f z.1) i := by
    intro i
    unfold siteFac
    simp
  show g z.1 * ∏ i, siteFac p f ∅ z.1 i (z.2 i) = g z.1 * ∏ i, siteMean (p z.1) (f z.1) i
  rw [Finset.prod_congr rfl (fun i _ => h i)]

/-- Two-level sum identity: constant + centered size part + nonempty site components. -/
theorem two_level_sum (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ)
    (f : ν → ∀ i, α i → ℝ) (z : ν × (∀ i, α i)) :
    g z.1 * MQNoise.prodFn (f z.1) z.2
      = sizeMean q p g f + level1 q p g f z
        + ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅, component p g f A z := by
  rw [prod_decomp p g f z,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (Finset.univ : Finset (Fin m))),
    component_empty]
  unfold level1
  ring

theorem component_eq_coef (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ) (f : ν → ∀ i, α i → ℝ)
    (A : Finset (Fin m)) (z : ν × (∀ i, α i)) :
    component p g f A z = compCoef p g f A z.1 * MQNoise.prodFn (cfac p f A z.1) z.2 := by
  unfold component compCoef MQNoise.prodFn
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold siteFac cfac
  by_cases hi : i ∈ A
  · rw [if_pos hi, if_pos hi, if_pos hi]; ring
  · rw [if_neg hi, if_neg hi, if_neg hi]; ring

theorem cfac_cent (p : ν → ∀ i, α i → ℝ) (f : ν → ∀ i, α i → ℝ)
    (hp : ∀ n i, ∑ b, p n i b = 1) (A : Finset (Fin m)) :
    ∀ n, ∀ i ∈ A, ∑ b, p n i b * cfac p f A n i b = 0 := by
  intro n i hi
  have h1 : ∀ b, p n i b * cfac p f A n i b
      = p n i b * f n i b - siteMean (p n) (f n) i * p n i b := by
    intro b; unfold cfac; rw [if_pos hi]; ring
  rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_sub_distrib, ← Finset.mul_sum, hp n i]
  unfold siteMean; ring

theorem cfac_one (p : ν → ∀ i, α i → ℝ) (f : ν → ∀ i, α i → ℝ) (A : Finset (Fin m)) :
    ∀ n i, i ∉ A → ∀ b, cfac p f A n i b = 1 := by
  intro n i hi b
  unfold cfac
  rw [if_neg hi]

/-- Additivity of the group noise. -/
theorem groupRetain_add (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ)
    (F G : ν × (∀ i, α i) → ℝ) (z : ν × (∀ i, α i)) :
    MQNoise.groupRetain t q p (fun w => F w + G w) z
      = MQNoise.groupRetain t q p F z + MQNoise.groupRetain t q p G z := by
  simp only [MQNoise.groupRetain, MQNoise.retain, MQNoise.expect, mul_add,
    Finset.sum_add_distrib]
  ring

/-- Finite additivity of the group noise. -/
theorem groupRetain_sum (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ν × (∀ i, α i) → ℝ)
    (z : ν × (∀ i, α i)) :
    MQNoise.groupRetain t q p (fun w => ∑ k ∈ s, F k w) z
      = ∑ k ∈ s, MQNoise.groupRetain t q p (F k) z := by
  refine Finset.induction_on s ?_ ?_
  · simp [MQNoise.groupRetain, MQNoise.retain, MQNoise.expect]
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    rw [groupRetain_add, ih]

/-- Eigenvalue one on constants. -/
theorem groupRetain_const (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ)
    (hp : ∀ n i, ∑ b, p n i b = 1) (hq : ∑ n, q n = 1) (c : ℝ) (z : ν × (∀ i, α i)) :
    MQNoise.groupRetain t q p (fun _ => c) z = c := by
  simp only [MQNoise.groupRetain]
  rw [MQNoise.retain_const t (p z.1) z.2 (hp z.1)]
  have h2 : ∑ n, q n * MQNoise.expect (p n) (fun _ => c) = ∑ n, q n * c :=
    Finset.sum_congr rfl (fun n _ => by rw [MQNoise.expect_const (p n) (hp n) c])
  rw [h2, ← Finset.sum_mul, hq]
  ring

/-- Eigenvalue `t` on the centered size level. -/
theorem groupRetain_level1 (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ)
    (f : ν → ∀ i, α i → ℝ) (hp : ∀ n i, ∑ b, p n i b = 1) (hq : ∑ n, q n = 1)
    (z : ν × (∀ i, α i)) :
    MQNoise.groupRetain t q p (level1 q p g f) z = t * level1 q p g f z := by
  have h1 : ∀ n, q n * (sizeFn p g f n - sizeMean q p g f)
      = q n * sizeFn p g f n - sizeMean q p g f * q n := fun n => by ring
  have hc : ∑ n, q n * (sizeFn p g f n - sizeMean q p g f) = 0 := by
    rw [Finset.sum_congr rfl (fun n _ => h1 n), Finset.sum_sub_distrib, ← Finset.mul_sum, hq]
    unfold sizeMean; ring
  exact MQNoise.group_size_only t q p (fun n => sizeFn p g f n - sizeMean q p g f) hp hc z

/-- Eigenvalue `t^(|A|+1)` on nonempty site components. -/
theorem groupRetain_component (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ)
    (f : ν → ∀ i, α i → ℝ) (hp : ∀ n i, ∑ b, p n i b = 1)
    (A : Finset (Fin m)) (hA : A.Nonempty) (z : ν × (∀ i, α i)) :
    MQNoise.groupRetain t q p (component p g f A) z
      = t ^ (A.card + 1) * component p g f A z := by
  have hfun : component p g f A
      = fun w => compCoef p g f A w.1 * MQNoise.prodFn (cfac p f A w.1) w.2 :=
    funext (fun w => component_eq_coef p g f A w)
  rw [hfun]
  exact MQNoise.group_centered_prod t q p (compCoef p g f A) (cfac p f A) A hA hp
    (cfac_cent p f hp A) (cfac_one p f A) z

/-- Main theorem: exact spectral (polynomial in `t`) form of the group noise. -/
theorem groupRetain_spectral (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (g : ν → ℝ)
    (f : ν → ∀ i, α i → ℝ) (hp : ∀ n i, ∑ b, p n i b = 1) (hq : ∑ n, q n = 1)
    (z : ν × (∀ i, α i)) :
    MQNoise.groupRetain t q p (fun w => g w.1 * MQNoise.prodFn (f w.1) w.2) z
      = sizeMean q p g f + t * level1 q p g f z
        + ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅,
            t ^ (A.card + 1) * component p g f A z := by
  have hF : (fun w : ν × (∀ i, α i) => g w.1 * MQNoise.prodFn (f w.1) w.2)
      = fun w => sizeMean q p g f + level1 q p g f w
          + ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅, component p g f A w :=
    funext (fun w => two_level_sum q p g f w)
  rw [hF, groupRetain_add, groupRetain_add, groupRetain_const t q p hp hq,
    groupRetain_level1 t q p g f hp hq, groupRetain_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  exact groupRetain_component t q p g f hp A
    (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hA)) z

end MQSpectrum

#print axioms MQSpectrum.siteFac_cent
#print axioms MQSpectrum.cross_zero
#print axioms MQSpectrum.exists_mem_diff
#print axioms MQSpectrum.component_orth
#print axioms MQSpectrum.component_orth_size
#print axioms MQSpectrum.level0_orth_level1
#print axioms MQSpectrum.level0_orth_component
#print axioms MQSpectrum.level1_orth_component
#print axioms MQSpectrum.prod_decomp
#print axioms MQSpectrum.component_empty
#print axioms MQSpectrum.two_level_sum
#print axioms MQSpectrum.component_eq_coef
#print axioms MQSpectrum.groupRetain_add
#print axioms MQSpectrum.groupRetain_sum
#print axioms MQSpectrum.groupRetain_const
#print axioms MQSpectrum.groupRetain_level1
#print axioms MQSpectrum.groupRetain_component
#print axioms MQSpectrum.groupRetain_spectral
