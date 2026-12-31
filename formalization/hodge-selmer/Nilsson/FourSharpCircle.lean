module

public import Nilsson.FourSharpTensor
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The scalar obstruction from the diagonal Lie algebra and the circle

The diagonal Lie operators are the differences Ejj − Ekk.
Equality of their total multiplicities replaces a separate input
about the center of the simply connected cover.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Finset

variable {I U : Type*} [Fintype U]

/-- Every eigenvalue of a commuting operator gives the same shift
when the two shifted eigenvalues must be ±1. The equality is
cleared of denominator d. -/
theorem shift {d a c : ℤ} (hd : 0 < d)
    (pos : |d-a+c| = d) (neg : |-d-a+c| = d) : c = a := by
  rw [abs_eq hd.le] at pos neg
  omega

/-- Coordinate labels on a joint product. The coefficients are
the standard (+1) or dual (−1) signs. The index none denotes a
trivial slot. The signs in sig are the actual circle exponents
on the standard representation. -/
structure Labels (I : Type*) (d : ℕ) where
  tag : I → Option (Fin d)
  coeff : I → ℤ
  hod : I → ℤ
  sig : Fin d → ℤ
  range : ∀ i, |coeff i| = 1
  unit : ∀ i, |hod i| = 1
  active : ∀ i j, tag i = some j → hod i = coeff i * sig j

namespace Labels

variable {d : ℕ} (L : Labels I d)

def mark (j : Fin d) (i : I) := if L.tag i = some j then L.coeff i else 0
def trivial (i : I) := if L.tag i = none then L.hod i else 0
def total (i : I) := ∑ j, L.mark j i

def Invariant (x : U → I) : Prop :=
  (∀ j k, weight (L.mark j) x = weight (L.mark k) x) ∧ weight L.hod x = 0

theorem slot (i : I) : |L.total i| + |L.trivial i| = 1 := by
  cases h : L.tag i with
  | none => simp [total,mark,trivial,h,L.unit]
  | some j => simp [total,mark,trivial,h,L.range]

theorem circle (i : I) : L.hod i = (∑ j, L.mark j i * L.sig j) + L.trivial i := by
  cases h : L.tag i with
  | none => simp [mark,trivial,h]
  | some j => simp [mark,trivial,h,ite_mul,L.active i j h]

theorem cost (x : U → I) : |weight L.total x| + |weight L.trivial x| ≤ Fintype.card U := by
  unfold weight
  apply le_trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
  rw [← sum_add_distrib]
  simp [L.slot]

theorem balance (hd : 0 < d) {x : U → I} (h : L.Invariant x) :
    ∃ c : ℤ, weight L.total x = d * c ∧ weight L.trivial x = -c * ∑ j, L.sig j := by
  let j₀ : Fin d := ⟨0,hd⟩
  let c := weight (L.mark j₀) x
  have he (j) : weight (L.mark j) x = c := h.1 j j₀
  refine ⟨c,?_,?_⟩
  · unfold weight total
    rw [sum_comm]
    simp_rw [show ∀ j, (∑ i, L.mark j (x i)) = c from he]
    simp
  have hh := h.2
  unfold weight at hh ⊢
  simp_rw [L.circle] at hh
  rw [sum_add_distrib,sum_comm] at hh
  simp_rw [← sum_mul,show ∀ j, (∑ i, L.mark j (x i)) = c from he] at hh
  rw [← mul_sum] at hh
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_right hh

theorem lower (hd : 0 < d) {x : U → I} (h : L.Invariant x) (hn : weight L.total x ≠ 0) :
    (d:ℤ) ≤ |weight L.total x| ∧ |∑ j, L.sig j| ≤ |weight L.trivial x| := by
  obtain ⟨c,he,hc⟩ := L.balance hd h
  have hn' : c ≠ 0 := by intro h; rw [he,h,mul_zero] at hn; contradiction
  have hb : 1 ≤ |c| := abs_pos.mpr hn'
  rw [he,hc,abs_mul,abs_mul,abs_neg,abs_of_nonneg (Int.natCast_nonneg d)]
  exact ⟨le_mul_of_one_le_right (Int.natCast_nonneg _) hb,
    le_mul_of_one_le_left (abs_nonneg _) hb⟩

theorem length (hd : 0 < d) {x : U → I} (h : L.Invariant x) (hn : weight L.total x ≠ 0) :
    (d:ℤ) + |∑ j, L.sig j| ≤ Fintype.card U := by
  obtain ⟨a,b⟩ := L.lower hd h hn
  exact (add_le_add a b).trans (L.cost x)

end Labels
end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.shift
#print axioms Nilsson.FourSharp.Labels.balance
#print axioms Nilsson.FourSharp.Labels.length
