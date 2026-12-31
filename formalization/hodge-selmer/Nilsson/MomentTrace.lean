module

public import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Ring

/-!
# Trace interpolation in the cusp argument

The normalized trace vanishes against the powers below the top degree
exactly on the ground field. The derivative is the actual minimal
polynomial derivative, and the proof works in arbitrary separable degree.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Module Algebra Polynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [FiniteDimensional K F] [Algebra.IsSeparable K F]

def slope (b : PowerBasis K F) := aeval b.gen (derivative (minpoly K b.gen))

theorem top_dual (b : PowerBasis K F) (i : Fin b.dim) (hi : i.val + 1 = b.dim) :
    b.basis.traceDual i = 1 / slope b := by
  have hd := natDegree_minpolyDiv_succ b.isIntegral_gen
  rw [b.natDegree_minpoly] at hd
  rw [Basis.traceDual_powerBasis_eq, Nat.add_right_cancel (hi.trans hd.symm),
    (minpolyDiv_monic b.isIntegral_gen).coeff_natDegree]
  rfl

theorem trace_interpolation (b : PowerBasis K F) (x : F) :
    (∀ i : ℕ, i + 1 < b.dim → trace K F (x / slope b * b.gen^i) = 0) ↔
      ∃ c : K, x = algebraMap K F c := by
  have hd := natDegree_minpolyDiv_succ b.isIntegral_gen
  rw [b.natDegree_minpoly] at hd
  let i : Fin b.dim := ⟨b.dim-1,by omega⟩
  have hi : i.val+1 = b.dim := by unfold i; simp only; omega
  have he := top_dual b i hi
  have hs : slope b ≠ 0 := by
    intro hz
    rw [hz, div_zero] at he
    exact b.basis.traceDual.ne_zero i he
  constructor
  · intro h
    let c := b.basis.traceDual.repr (x / slope b) i
    have hc : x / slope b = c • b.basis.traceDual i := by
      apply b.basis.traceDual.ext_elem_iff.mpr
      intro j
      rw [map_smul, Finsupp.smul_apply, Basis.repr_self_apply, smul_eq_mul]
      by_cases hj : i = j
      · subst j
        simp [c]
      rw [ite_eq_right hj, mul_zero, Basis.traceDual_repr_apply, traceForm_apply, b.basis_eq_pow]
      have hne : i.val ≠ j.val := fun h => hj (Fin.ext h)
      exact h j.val (by omega)
    rw [he, Algebra.smul_def, ← mul_div_assoc, mul_one] at hc
    exact ⟨c,(div_left_inj₀ hs).mp hc⟩
  · rintro ⟨c,rfl⟩ j hj
    let k : Fin b.dim := ⟨j,by omega⟩
    have hk : k ≠ i := fun e => by
      have : j = i.val := congrArg Fin.val e
      omega
    rw [show b.gen^j = b.basis k from (b.basis_eq_pow k).symm,
      show algebraMap K F c / slope b = c • b.basis.traceDual i by
        rw [he, Algebra.smul_def, ← mul_div_assoc,mul_one],
      smul_mul_assoc, map_smul, Basis.trace_traceDual_mul, ite_eq_right hk, smul_zero]

end Nilsson.Moment
end
