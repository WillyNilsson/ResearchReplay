module

public import Nilsson.ShortLabels
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! The projective linear root can be infinity. The affine polynomial
then has degree three instead of four. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Polynomial
open scoped Classical

variable {k : Type*} [Field k]

def linearFactor : Option k → k[X]
  | none => 1
  | some t => X - C t

abbrev ProjectiveData (k : Type*) [Field k] := kˣ × Option k × Cubics k

def encode (x : ProjectiveData k) : k[X] :=
  C (x.1 : k) * (linearFactor x.2.1 * x.2.2.val)

theorem cubic_noroot (p : Cubics k) (t : k) : ¬ p.val.IsRoot t := by
  have hn := p.property.2.2
  have h := (irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hn]; decide : 2 ≤ p.val.natDegree) hn.le).mp p.property.2.1
  exact (roots_eq_zero_iff_not_isRoot p.property.1.ne_zero).mp h t

theorem affine_root (x : ProjectiveData k) (t : k) :
    (encode x).IsRoot t ↔ x.2.1 = some t := by
  rcases x with ⟨s,u,p⟩
  have h : p.val.eval t ≠ 0 := cubic_noroot p t
  cases u <;> simp [encode,linearFactor,IsRoot,h,sub_eq_zero,eq_comm]

theorem leading (x : ProjectiveData k) : (encode x).leadingCoeff = x.1 := by
  rcases x with ⟨s,u,p⟩
  have hm : (linearFactor u).Monic := by
    cases u
    · exact monic_one
    exact monic_X_sub_C _
  rw [encode,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,hm.leadingCoeff,
    p.property.1.leadingCoeff,one_mul,mul_one]

theorem encode_injective : Function.Injective (encode (k := k)) := by
  intro x y he
  have hs : x.1 = y.1 := Units.ext (by rw [← leading x,← leading y,he])
  have ht (t : k) : x.2.1 = some t ↔ y.2.1 = some t := by
    rw [← affine_root,← affine_root,he]
  have hu : x.2.1 = y.2.1 := by
    cases hx : x.2.1 with
    | some t => exact ((ht t).mp hx).symm
    | none =>
      cases hy : y.2.1 with
      | none => rfl
      | some t => exact hx.symm.trans ((ht t).mpr hy)
  refine Prod.ext hs (Prod.ext hu (Subtype.ext ?_))
  rw [encode,encode,hs,hu] at he
  have hn : linearFactor y.2.1 ≠ 0 := by
    cases y.2.1
    · exact one_ne_zero
    exact X_sub_C_ne_zero _
  exact mul_left_cancel₀ hn (mul_left_cancel₀ (C_ne_zero.mpr y.1.ne_zero) he)

def root13 (p : k[X]) :=
  (p.natDegree = 3 ∧ Irreducible p) ∨
    (p.natDegree = 4 ∧ p.Separable ∧ ∃! t, p.IsRoot t)

theorem encoded [Finite k] (x : ProjectiveData k) : root13 (encode x) := by
  rcases x with ⟨s,u,p⟩
  have hs : IsUnit (C (s : k)) := s.isUnit.map C
  have hd := p.property.2.2
  cases u with
  | none =>
    left
    simp only [encode,linearFactor,one_mul,natDegree_C_mul s.ne_zero,hd,true_and]
    exact (associated_unit_mul_right p.val _ hs).irreducible p.property.2.1
  | some t =>
    right
    refine ⟨?_,?_,t,(affine_root _ _).mpr rfl,fun a ha =>
      (Option.some.inj ((affine_root _ _).mp ha)).symm⟩
    · rw [encode,natDegree_C_mul s.ne_zero]
      change ((X-C t)*p.val).natDegree = 4
      rw [natDegree_mul (X_sub_C_ne_zero _) p.property.1.ne_zero,natDegree_X_sub_C,hd]
    apply Separable.unit_mul hs
    apply separable_X_sub_C.mul (PerfectField.separable_of_irreducible p.property.2.1)
    rw [Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C _),dvd_iff_isRoot]
    exact cubic_noroot _ _

end Nilsson.Bit
end
