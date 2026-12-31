import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RankDetGap

Abstract form of "the gap" paragraph.  Here `K` plays the role of `K_0(T)`, `Pic` that of
`Pic(T)`, `H ≤ K` is the subgroup of classes coming from `X`, `det : K →+ Pic` is the
determinant of virtual classes, and `line : Pic → K` sends a line bundle to its class.
`line` is only a function (not additive).  We assume `det (line p) = p` and that
`line p ∈ H` whenever `p` is extendible, i.e. `p ∈ H.map det`.

The geometric input (that the determinant of a class from `X` restricts from `Pic X`, and
that the class of a restricted line is a restricted class) is isolated exactly in these
hypotheses.  No rank gap is assumed.
-/

namespace RankDetGap

section General

variable {K P : Type*} [AddCommGroup K] [AddCommGroup P]

/-- Every solution `p` of `e + line p ∈ H` has the form `p = -det e + j` with `j` extendible. -/
theorem solution_shift (H : AddSubgroup K) (det : K →+ P) (line : P → K)
    (hdet : ∀ p, det (line p) = p) (e : K) (p : P) (h : e + line p ∈ H) :
    ∃ j ∈ H.map det, p = -det e + j := by
  refine ⟨det e + p, ?_, by abel⟩
  rw [AddSubgroup.mem_map]
  exact ⟨e + line p, h, by rw [map_add, hdet]⟩

/-- Characterization: a solution exists iff one exists of the form `-det e + j`,
`j` extendible. -/
theorem exists_iff (H : AddSubgroup K) (det : K →+ P) (line : P → K)
    (hdet : ∀ p, det (line p) = p) (e : K) :
    (∃ p, e + line p ∈ H) ↔ ∃ j ∈ H.map det, e + line (-det e + j) ∈ H := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨j, hj, rfl⟩ := solution_shift H det line hdet e p h
    exact ⟨j, hj, h⟩
  · rintro ⟨j, _, h⟩
    exact ⟨_, h⟩

/-- If `det e` extends, every solution line is extendible and its class lies in `H`. -/
theorem solution_extends (H : AddSubgroup K) (det : K →+ P) (line : P → K)
    (hdet : ∀ p, det (line p) = p) (hline : ∀ p ∈ H.map det, line p ∈ H)
    (e : K) (hext : det e ∈ H.map det) (p : P) (h : e + line p ∈ H) :
    p ∈ H.map det ∧ line p ∈ H := by
  obtain ⟨j, hj, hp⟩ := solution_shift H det line hdet e p h
  have hpm : p ∈ H.map det := by
    rw [hp]; exact add_mem (neg_mem hext) hj
  exact ⟨hpm, hline p hpm⟩

/-- If `det e` extends, a solution exists iff `e ∈ H`. -/
theorem exists_iff_mem (H : AddSubgroup K) (det : K →+ P) (line : P → K)
    (hdet : ∀ p, det (line p) = p) (hline : ∀ p ∈ H.map det, line p ∈ H)
    (e : K) (hext : det e ∈ H.map det) :
    (∃ p, e + line p ∈ H) ↔ e ∈ H := by
  constructor
  · rintro ⟨p, h⟩
    have hl := (solution_extends H det line hdet hline e hext p h).2
    have he : e = (e + line p) - line p := by abel
    rw [he]
    exact sub_mem h hl
  · intro he
    exact ⟨0, add_mem he (hline 0 (zero_mem _))⟩

end General

section RingVersion

variable {R P : Type*} [Ring R] [AddCommGroup P]

/-- Multiplicative twist: in a ring representation with `det (x * line p) = det x + rank x • p`,
every solution of `e * line p ∈ H` satisfies `rank e • p = -det e + j`, `j` extendible. -/
theorem mul_line_shift (H : AddSubgroup R) (det : R →+ P) (rank : R →+ ℤ) (line : P → R)
    (hmul : ∀ x p, det (x * line p) = det x + rank x • p) (e : R) (p : P)
    (h : e * line p ∈ H) : ∃ j ∈ H.map det, rank e • p = -det e + j := by
  refine ⟨det e + rank e • p, ?_, by abel⟩
  rw [AddSubgroup.mem_map]
  exact ⟨_, h, hmul e p⟩

/-- Conversely, if `H` is stable under multiplication by extendible lines and `e ∈ H`, then
every extendible `j` gives a solution, so the parameter `j` genuinely ranges over a family. -/
theorem mul_line_family (H : AddSubgroup R) (det : R →+ P) (line : P → R)
    (hHmul : ∀ x ∈ H, ∀ q ∈ H.map det, x * line q ∈ H) (e : R) (he : e ∈ H)
    (j : P) (hj : j ∈ H.map det) : e * line j ∈ H ∧ det (e * line j) ∈ H.map det := by
  have h1 := hHmul e he j hj
  refine ⟨h1, ?_⟩
  rw [AddSubgroup.mem_map]
  exact ⟨_, h1, rfl⟩

end RingVersion

section Model

/-- Model: `K = ℤ × ℤ` (rank, first Chern class), `Pic = ℤ`, `det = snd`. -/
def mDet : ℤ × ℤ →+ ℤ := AddMonoidHom.snd ℤ ℤ

/-- `H` = classes with trivial determinant (only trivial line bundles extend). -/
def mH : AddSubgroup (ℤ × ℤ) := mDet.ker

/-- Class of a line bundle of degree `p`. -/
def mLine (p : ℤ) : ℤ × ℤ := (1, p)

lemma mDet_apply (x : ℤ × ℤ) : mDet x = x.2 := rfl

lemma mem_mH (x : ℤ × ℤ) : x ∈ mH ↔ x.2 = 0 := by
  unfold mH
  rw [AddMonoidHom.mem_ker]
  rfl

lemma mem_map (p : ℤ) : p ∈ mH.map mDet ↔ p = 0 := by
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_mH] at hx
    rw [mDet_apply]
    exact hx
  · rintro rfl
    exact ⟨0, zero_mem _, map_zero _⟩

/-- The model satisfies the standing hypotheses. -/
theorem model_hyps :
    (∀ p, mDet (mLine p) = p) ∧ ∀ p ∈ mH.map mDet, mLine p ∈ mH := by
  refine ⟨fun p => rfl, fun p hp => ?_⟩
  rw [mem_map] at hp
  subst hp
  rw [mem_mH]
  rfl

/-- Scope: explicit model where `det e` is obstructed, `e ∉ H`, yet `e + line (-1) ∈ H`. -/
theorem model_gap :
    ((1, 1) : ℤ × ℤ) ∉ mH ∧ mDet (1, 1) ∉ mH.map mDet ∧
      ((1, 1) : ℤ × ℤ) + mLine (-1) ∈ mH := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_mH]; norm_num
  · rw [mem_map, mDet_apply]; norm_num
  · rw [mem_mH]; simp [mLine]

/-- With `H = ⊤` the solution `p = 5` differs from `-det e = -1`: the parameter `j` is needed. -/
theorem model_j_needed :
    ((1, 1) : ℤ × ℤ) + mLine 5 ∈ (⊤ : AddSubgroup (ℤ × ℤ)) ∧
      (5 : ℤ) ≠ -mDet (1, 1) := by
  refine ⟨AddSubgroup.mem_top _, ?_⟩
  rw [mDet_apply]
  norm_num

end Model

end RankDetGap

-- Scope: solution set of `e + line p ∈ H` lies in `-det e + H.map det`.
#print axioms RankDetGap.solution_shift
-- Scope: existence characterization via the parameter `j`.
#print axioms RankDetGap.exists_iff
-- Scope: when `det e` extends, every solution line extends.
#print axioms RankDetGap.solution_extends
-- Scope: when `det e` extends, existence iff `e ∈ H`.
#print axioms RankDetGap.exists_iff_mem
-- Scope: multiplicative (ring) version of the shift.
#print axioms RankDetGap.mul_line_shift
-- Scope: family of solutions in the ring version.
#print axioms RankDetGap.mul_line_family
-- Scope: explicit model of the obstructed case.
#print axioms RankDetGap.model_gap
-- Scope: model showing `j` is needed.
#print axioms RankDetGap.model_j_needed
