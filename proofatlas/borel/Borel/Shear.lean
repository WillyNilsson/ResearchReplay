import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Real.Basic
import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A two-shear inequality for dual probabilities

The input consists of the height laws for multiplication by the uniformizer
on the dual, a probability off the trivial character, the four low-height
bounds from translations, and the four almost-invariance bounds for shears.
This argument includes infinite heights. It uses no Fourier analysis internally.
-/

open Set

namespace Shear

variable {X : Type*} [AddCommMonoid X]

/-- Height is the first nontrivial digit, with infinite height only at zero. -/
structure Digits (X : Type*) [AddCommMonoid X] where
  h : X → WithTop ℕ
  shift : ℕ → X → X
  top : ∀ x, h x = ⊤ ↔ x = 0
  step : ∀ i x (n : ℕ), h x = ↑(n + i) → h (shift i x) = ↑n
  sum : ∀ x y, h x < h y → h (x + y) = h x

namespace Digits

variable (D : Digits X)

def first : Set (X × X) := {p | D.h p.1 ≠ ⊤ ∧ D.h p.1 ≤ D.h p.2}

def second : Set (X × X) := {p | D.h p.2 < D.h p.1}

def high : Set (X × X) :=
  {p | ↑(2:ℕ) ≤ D.h p.1 ∧ ↑(2:ℕ) ≤ D.h p.2}

def right (i : ℕ) (p : X × X) : X × X := (p.1, D.shift i p.1 + p.2)

def left (i : ℕ) (p : X × X) : X × X := (D.shift i p.2 + p.1, p.2)

theorem split_nonzero : D.first ∪ D.second = {p : X × X | p ≠ 0} := by
  ext p
  constructor
  · rintro (⟨a, _⟩ | b) rfl
    · exact a ((D.top _).mpr rfl)
    · change D.h 0 < D.h 0 at b
      exact lt_irrefl _ b
  · intro hn
    rcases le_or_gt (D.h p.1) (D.h p.2) with h | h
    · refine Or.inl ⟨fun he => hn ?_, h⟩
      exact Prod.ext ((D.top _).mp he) ((D.top _).mp (top_unique (he ▸ h)))
    · exact Or.inr h

theorem separate : Disjoint D.first D.second :=
  disjoint_left.mpr fun _ hp hq => not_lt_of_ge hp.2 hq

/-- The gap between the output heights recovers the shear exponent. -/
def region (i : ℕ) : Set (X × X) :=
  {p | ∃ n : ℕ, D.h p.1 = ↑(n + i) ∧ D.h p.2 = ↑n}

theorem distinct : Disjoint (D.region 1) (D.region 2) := by
  apply disjoint_left.mpr
  rintro p ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
  have e : a+1 = b+2 := WithTop.coe_eq_coe.mp (ha.symm.trans hb)
  have f : a = b := WithTop.coe_eq_coe.mp (ea.symm.trans eb)
  omega

private theorem pair {x y : X} {i : ℕ} (hi : 0 < i) (hi' : i ≤ 2)
    (hx : D.h x ≠ ⊤) (hh : ↑(2:ℕ) ≤ D.h x) (hxy : D.h x ≤ D.h y) :
    (x, D.shift i x + y) ∈ D.region i := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hx
  have : 2 ≤ m := WithTop.coe_le_coe.mp (hh.trans_eq hm.symm)
  obtain ⟨n, hn⟩ : ∃ n, m = n+i := ⟨m-i, by omega⟩
  subst m
  have hs := D.step i x n hm.symm
  have lt : D.h (D.shift i x) < D.h y := by
    refine lt_of_lt_of_le ?_ hxy
    rw [hs, ← hm]
    apply (WithTop.coe_lt_coe (a := n+i) (b := n)).mpr
    omega
  exact ⟨n, hm.symm, (D.sum _ _ lt).trans hs⟩

private theorem right_mem {i : ℕ} (hi : 0 < i) (hi' : i ≤ 2) :
    D.right i '' (D.first ∩ D.high) ⊆ D.region i := by
  rintro _ ⟨p, ⟨⟨ht, hl⟩, hh⟩, rfl⟩
  exact D.pair hi hi' ht hh.1 hl

private theorem left_mem {i : ℕ} (hi : 0 < i) (hi' : i ≤ 2) :
    D.left i '' (D.second ∩ D.high) ⊆ Prod.swap ⁻¹' D.region i := by
  rintro _ ⟨p, ⟨hl, hh⟩, rfl⟩
  change D.h p.2 < D.h p.1 at hl
  have ht := WithTop.lt_top_iff_ne_top.mp (hl.trans_le le_top)
  exact D.pair hi hi' ht hh.2 hl.le

private theorem region_lt {i : ℕ} (hi : 0 < i) {p : X × X}
    (hp : p ∈ D.region i) : D.h p.2 < D.h p.1 := by
  obtain ⟨n, he, hf⟩ := hp
  rw [he, hf]
  apply (WithTop.coe_lt_coe (a := n+i) (b := n)).mpr
  omega

theorem two_right :
    Disjoint (D.right 1 '' (D.first ∩ D.high)) (D.right 2 '' (D.first ∩ D.high)) ∧
    (D.right 1 '' (D.first ∩ D.high)) ∪ (D.right 2 '' (D.first ∩ D.high)) ⊆ D.second := by
  have h := D.right_mem (i := 1) (by decide) (by decide)
  have g := D.right_mem (i := 2) (by decide) (by decide)
  refine ⟨D.distinct.mono h g, ?_⟩
  rintro p (hp | hp)
  · exact D.region_lt (by decide) (h hp)
  · exact D.region_lt (by decide) (g hp)

theorem two_left :
    Disjoint (D.left 1 '' (D.second ∩ D.high)) (D.left 2 '' (D.second ∩ D.high)) ∧
    (D.left 1 '' (D.second ∩ D.high)) ∪ (D.left 2 '' (D.second ∩ D.high)) ⊆ D.first := by
  have h := D.left_mem (i := 1) (by decide) (by decide)
  have g := D.left_mem (i := 2) (by decide) (by decide)
  refine ⟨disjoint_left.mpr (fun _ hp hq => disjoint_left.mp D.distinct (h hp) (g hq)), ?_⟩
  intro p hp
  have lt : D.h p.1 < D.h p.2 := by
    rcases hp with hp | hp
    · exact D.region_lt (p := p.swap) (i := 1) (by decide) (h hp)
    · exact D.region_lt (p := p.swap) (i := 2) (by decide) (g hp)
  exact ⟨WithTop.lt_top_iff_ne_top.mp (lt.trans_le le_top), lt.le⟩

end Digits

open MeasureTheory

variable [MeasurableSpace (X × X)] [DiscreteMeasurableSpace (X × X)]
    (D : Digits X) (ρ : Measure (X × X)) [IsFiniteMeasure ρ] (M : ℝ)

/-- The four translation errors and four shear errors used in the estimate. -/
structure Errors : Prop where
  low₁ : ∀ i : ℕ, i < 2 → ρ.real {p | D.h p.1 = ↑i} ≤ M^2 / 2
  low₂ : ∀ i : ℕ, i < 2 → ρ.real {p | D.h p.2 = ↑i} ≤ M^2 / 2
  right : ∀ i : ℕ, 0 < i → i ≤ 2 → ∀ U, ρ.real U ≤ ρ.real (D.right i '' U) + M
  left : ∀ i : ℕ, 0 < i → i ≤ 2 → ∀ U, ρ.real U ≤ ρ.real (D.left i '' U) + M

private theorem low {a : WithTop ℕ} (h : ¬ ↑(2:ℕ) ≤ a) :
    a = ↑(0:ℕ) ∨ a = ↑(1:ℕ) := by
  obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp (show a ≠ ⊤ by
    rintro rfl
    exact h le_top)
  have hn : n < 2 := WithTop.coe_lt_coe.mp (lt_of_not_ge h)
  interval_cases n <;> simp

omit [DiscreteMeasurableSpace (X × X)] in
private theorem mass_high (e : Errors D ρ M)
    (unit : ρ.real {p : X × X | p ≠ 0} = 1) :
    1 ≤ ρ.real (D.first ∩ D.high) + ρ.real (D.second ∩ D.high) + 2*M^2 := by
  let L (i : ℕ) := {p : X × X | D.h p.1 = ↑i}
  let R (i : ℕ) := {p : X × X | D.h p.2 = ↑i}
  let A := D.first ∩ D.high
  let B := D.second ∩ D.high
  have cov : {p : X × X | p ≠ 0} ⊆ (A ∪ B) ∪ ((L 0 ∪ L 1) ∪ (R 0 ∪ R 1)) := by
    intro p hp
    by_cases h : ↑(2:ℕ) ≤ D.h p.1
    · by_cases g : ↑(2:ℕ) ≤ D.h p.2
      · rw [← D.split_nonzero] at hp
        rcases hp with hp | hp
        · exact Or.inl (Or.inl ⟨hp, h, g⟩)
        · exact Or.inl (Or.inr ⟨hp, h, g⟩)
      · exact Or.inr (Or.inr (low g))
    · exact Or.inr (Or.inl (low h))
  have b := (measureReal_mono (μ := ρ) cov).trans (measureReal_union_le _ _)
  rw [unit] at b
  have l : ρ.real (L 0 ∪ L 1) ≤ M^2 := by
    refine (measureReal_union_le _ _).trans ?_
    exact (add_le_add (e.low₁ 0 (by decide)) (e.low₁ 1 (by decide))).trans (by linarith)
  have r : ρ.real (R 0 ∪ R 1) ≤ M^2 := by
    refine (measureReal_union_le _ _).trans ?_
    exact (add_le_add (e.low₂ 0 (by decide)) (e.low₂ 1 (by decide))).trans (by linarith)
  refine b.trans (add_le_add (measureReal_union_le _ _) ?_)
  exact (measureReal_union_le _ _).trans ((add_le_add l r).trans (by linarith))

omit [AddCommMonoid X] in
private theorem double {U V : Set (X × X)} {s t : X × X → X × X}
    (hs : ρ.real U ≤ ρ.real (s '' U) + M) (ht : ρ.real U ≤ ρ.real (t '' U) + M)
    (h : Disjoint (s '' U) (t '' U) ∧ (s '' U) ∪ (t '' U) ⊆ V) :
    2 * ρ.real U ≤ ρ.real V + 2*M := by
  have b := measureReal_mono (μ := ρ) h.2
  rw [measureReal_union h.1 MeasurableSet.of_discrete] at b
  linarith

theorem inequality (e : Errors D ρ M) (unit : ρ.real {p : X × X | p ≠ 0} = 1) :
    1 ≤ 4*M + 4*M^2 := by
  have g : ρ.real D.first + ρ.real D.second = 1 := by
    rw [← measureReal_union D.separate MeasurableSet.of_discrete, D.split_nonzero, unit]
  have r := double ρ M (e.right 1 (by decide) (by decide) _)
    (e.right 2 (by decide) (by decide) _) D.two_right
  have l := double ρ M (e.left 1 (by decide) (by decide) _)
    (e.left 2 (by decide) (by decide) _) D.two_left
  linarith [mass_high D ρ M e unit]

theorem root_bound (e : Errors D ρ M) (unit : ρ.real {p : X × X | p ≠ 0} = 1) (hm : 0 ≤ M) :
    (Real.sqrt 2 - 1) / 2 ≤ M := by
  have hs : Real.sqrt 2 ≤ 2*M + 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith [inequality D ρ M e unit]⟩
  linarith

theorem gap (e : Errors D ρ M) (unit : ρ.real {p : X × X | p ≠ 0} = 1) (hm : 0 ≤ M) :
    1 / 5 < M := by
  by_contra! h
  nlinarith [inequality D ρ M e unit]

end Shear
#print axioms Shear.gap
