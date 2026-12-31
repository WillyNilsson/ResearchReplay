module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Independent CM signs for a diagonal skew-Hermitian form -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.CMType

open Complex Finset
open scoped ComplexConjugate Classical

def phase (z : ℂ) : ℂ := if 0 < z.im then I else -I
def term (z x y : ℂ) : ℝ := 2 * (z*x*conj y).re

theorem signs (z : ℂ) : phase z = I ∨ phase z = -I := by unfold phase; split <;> simp

theorem term_alt {z : ℂ} (h : conj z = -z) (x y : ℂ) : term z x y = -term z y x := by
  have he : conj (z*x*conj y) = -(z*y*conj x) := by
    rw [map_mul,map_mul,h,starRingEnd_self_apply]
    ring
  have hh := congrArg Complex.re he
  rw [Complex.conj_re,Complex.neg_re] at hh
  unfold term
  rw [hh,mul_neg]

theorem term_pos {z : ℂ} (hn : z ≠ 0) (h : conj z = -z) (x : ℂ) (hx : x ≠ 0) :
    0 < term z x (phase z * x) := by
  have hr := congrArg Complex.re h
  rw [Complex.conj_re,Complex.neg_re] at hr
  have hi : z.im ≠ 0 := fun he => hn (Complex.ext (by simp; linarith) he)
  have he : term z x (phase z * x) = 2 * ((z * conj (phase z)).re * normSq x) := by
    unfold term
    rw [map_mul,show z*x*(conj (phase z)*conj x) =
      z*conj (phase z)*(x*conj x) by ring,Complex.mul_conj]
    simp
  rw [he]
  refine mul_pos zero_lt_two (mul_pos ?_ (Complex.normSq_pos.mpr hx))
  rcases hi.lt_or_gt with hp|hp
  · simp [phase,hp.not_gt,hp]
  simp [phase,hp]

variable {ι : Type*} [Fintype ι]

def form (a : ι → ℂ) (x y : ι → ℂ) := ∑ i, term (a i) (x i) (y i)
def J (a : ι → ℂ) (x : ι → ℂ) (i : ι) := phase (a i) * x i

omit [Fintype ι] in
theorem square (a x : ι → ℂ) : J a (J a x) = -x := by
  funext i
  simp only [J,← mul_assoc,Pi.neg_apply]
  rcases signs (a i) with h|h <;> simp [h]

theorem invariant (a x y : ι → ℂ) : form a (J a x) (J a y) = form a x y := by
  apply sum_congr rfl
  intro i _
  have he : phase (a i) * conj (phase (a i)) = 1 := by
    rcases signs (a i) with h|h <;> simp [h]
  unfold term J
  rw [map_mul,show a i*(phase (a i)*x i)*(conj (phase (a i))*conj (y i)) =
    a i*x i*conj (y i)*(phase (a i)*conj (phase (a i))) by ring,he,mul_one]

theorem alternating (a : ι → ℂ) (ha : ∀ i, conj (a i) = -a i) (x : ι → ℂ) :
    form a x x = 0 := by
  apply sum_eq_zero
  intro i _
  have := term_alt (ha i) (x i) (x i)
  linarith

theorem positive (a : ι → ℂ) (hn : ∀ i, a i ≠ 0) (ha : ∀ i, conj (a i) = -a i)
    (x : ι → ℂ) (hx : x ≠ 0) : 0 < form a x (J a x) := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  apply sum_pos'
  · intro j _
    by_cases h : x j = 0
    · simp [term,h]
    exact (term_pos (hn j) (ha j) _ h).le
  exact ⟨i,mem_univ i,term_pos (hn i) (ha i) _ hi⟩

end Nilsson.FourMain.CMType

#print axioms Nilsson.FourMain.CMType.term_pos
#print axioms Nilsson.FourMain.CMType.square
#print axioms Nilsson.FourMain.CMType.invariant
#print axioms Nilsson.FourMain.CMType.positive
