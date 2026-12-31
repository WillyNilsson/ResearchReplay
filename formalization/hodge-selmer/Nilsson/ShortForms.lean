module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.Ring

/-! Cubic coordinates, with the irreducibility condition checked by roots. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Polynomial
open scoped Classical

variable {k : Type*} [Field k]

def named (a b c : k) : k[X] := X^3 + C a*X^2 + C b*X + C c

theorem named_degree (a b c : k) : (named a b c).IsMonicOfDegree 3 := by
  apply IsMonicOfDegree.add_right
  · apply IsMonicOfDegree.add_right
    · apply (isMonicOfDegree_X_pow k 3).add_right
      exact (natDegree_C_mul_le ..).trans_lt ((natDegree_X_pow_le 2).trans_lt (by decide))
    exact (natDegree_C_mul_le ..).trans_lt (natDegree_X_le.trans_lt (by decide))
  simp

theorem named_exists (p : k[X]) (hm : p.Monic) (hd : p.natDegree = 3) :
    p = named (p.coeff 2) (p.coeff 1) (p.coeff 0) := by
  have hc : p.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  have h := p.as_sum_range_C_mul_X_pow
  rw [hd] at h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hc,map_one,one_mul,pow_zero,pow_one,
    mul_one,zero_add] at h
  exact h.trans (by unfold named; ring)

theorem named_inj {a b c u v w : k} (h : named a b c = named u v w) :
    a = u ∧ b = v ∧ c = w := by
  have h₂ := congrArg (fun p : k[X] => p.coeff 2) h
  have h₁ := congrArg (fun p : k[X] => p.coeff 1) h
  have h₀ := congrArg (fun p : k[X] => p.coeff 0) h
  simp [named,coeff_X_pow,coeff_C] at h₂ h₁ h₀
  exact ⟨h₂,h₁,h₀⟩

theorem named_irr (a b c : k) :
    Irreducible (named a b c) ↔ ∀ x : k, x^3 + a*x^2 + b*x + c ≠ 0 := by
  have hp := named_degree a b c
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hp.natDegree_eq]; decide) hp.natDegree_eq.le,
    roots_eq_zero_iff_not_isRoot hp.monic.ne_zero]
  simp [named,IsRoot]

end Nilsson.Bit
end
