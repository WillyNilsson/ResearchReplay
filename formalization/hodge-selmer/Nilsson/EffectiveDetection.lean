module

public import Nilsson.EffectiveRelation
public import Nilsson.EffectiveCriterion

/-!
# Sharp detection criterion for the prescribed elliptic generators
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

open Finset
open scoped Classical

variable {I H : Type*} [Fintype I] [AddGroup H] [Fintype H]

theorem mass_cast (v : I → ℤ) : (mass v : ℝ) = ∑ i, |(v i:ℝ)| := by
  simp [mass]

theorem mass_one (v : I → ℤ) (h : mass v = 1) : v ∈ elliptic I := by
  obtain ⟨l,⟨hl,hs⟩,he⟩ := write_mass v
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (he.trans h)
  simp only [List.sum_singleton] at hs
  rw [← hs]
  exact hl _ (List.mem_singleton_self _)

namespace Signs

variable (S : Signs I H)

/-- The odd determinant assumption in Theorem cost follows in the
elliptic setting from the unit exponents of its conjugate lines. -/
theorem determinant (v : I → ℤ) (unit : ∀ g, |S.exponentZ v g| = 1) :
    v ∈ elliptic I := by
  have he := S.mean_square (fun i => (v i:ℝ))
  have hs (g : H) : S.exponent (fun i => (v i:ℝ)) g ^ 2 = 1 := by
    rw [← sq_abs, show |S.exponent _ g| = 1 from unit g,one_pow]
  simp only [hs,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  have hc : ∑ i, (v i:ℝ)^2 = 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
      (Fintype.card H:ℝ) ≠ 0) (he.symm.trans (mul_one _).symm)
  have hmass : mass v ≤ 1 := by
    suffices (mass v:ℝ) ≤ 1 by exact_mod_cast this
    rw [mass_cast,← hc]
    refine sum_le_sum (fun i _ => ?_)
    have hi : (v i).natAbs ≤ (v i).natAbs ^ 2 := Nat.le_self_pow (by decide) _
    have ht : ((v i).natAbs:ℝ) ≤ ((v i).natAbs:ℝ) ^ 2 := by exact_mod_cast hi
    simpa [sq_abs] using ht
  apply mass_one
  rcases Nat.eq_zero_or_pos (mass v) with hz|hz
  · have hv := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (v i).natAbs)).mp hz
    have hh (i : I) : v i = 0 := Int.natAbs_eq_zero.mp (hv i (mem_univ i))
    simp [hh] at hc
  omega

def Detects : Prop :=
  ∀ (v : I → ℤ) (w r : ℤ), S.level (fun i => (v i:ℝ)) + 2*r ≤ w ↔
    (length (elliptic I) v:ℤ)+2*r ≤ w

theorem detects_iff (c : H) (hc : ∀ i, S.ε i c = -1) :
    S.Detects ↔ S.Independent := by
  constructor
  · intro hd
    by_contra hn
    obtain ⟨v,w,_,hh,ht⟩ := S.discrepancy hn c hc 1
    have ha := (hh 1).mpr le_rfl
    have hb := (hd v w 1).mp (by simpa using ha)
    exact (by decide : ¬ (1:ℤ) ≤ 0) ((ht 1).mp hb)
  intro h v w r
  rw [S.unrestricted h, ← mass_cast, elliptic_length]
  exact_mod_cast Iff.rfl

end Signs
end Nilsson.Effective

#print axioms Nilsson.Effective.Signs.determinant
#print axioms Nilsson.Effective.Signs.detects_iff
