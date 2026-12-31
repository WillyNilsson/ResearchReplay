module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Orthogonal and symplectic models for Proposition realize

A signed permutation specifies both the form and J. It is closed
under the ordinary tensor product on coordinate spaces, so the
calculation works in mixed words of arbitrary length.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Compact

open scoped ComplexConjugate
open Finset

structure Slot (ι : Type*) where
  d : ℕ
  p : Equiv.Perm ι
  invol : ∀ i, p (p i) = i
  s : ι → ℂ
  real : ∀ i, conj (s i) = s i
  unit : ∀ i, s i * s i = 1
  parity : ∀ i, s i * s (p i) = (-1:ℂ)^d

namespace Slot

def orthogonal (ι : Type*) : Slot ι where
  d := 0
  p := Equiv.refl ι
  invol := fun _ => rfl
  s := fun _ => 1
  real := fun _ => map_one _
  unit := fun _ => one_mul _
  parity := fun _ => by simp

/-- With the two halves in the order left, right, J = −Ω conj. -/
def symplectic (ι : Type*) : Slot (ι ⊕ ι) where
  d := 1
  p := Equiv.sumComm ι ι
  invol := by rintro (_|_) <;> rfl
  s := Sum.elim (fun _ => -1) (fun _ => 1)
  real := by rintro (_|_) <;> simp
  unit := by rintro (_|_) <;> simp
  parity := by rintro (_|_) <;> simp

variable {ι κ : Type*} (A : Slot ι) (B : Slot κ)

def tensor : Slot (ι × κ) where
  d := A.d + B.d
  p := A.p.prodCongr B.p
  invol := by rintro ⟨i,j⟩; simp [A.invol, B.invol]
  s := fun ij => A.s ij.1 * B.s ij.2
  real := by intro ij; rw [map_mul, A.real, B.real]
  unit := by intro ij; rw [mul_mul_mul_comm, A.unit, B.unit, mul_one]
  parity := by
    rintro ⟨i,j⟩
    change A.s i * B.s j * (A.s (A.p i) * B.s (B.p j)) = _
    rw [mul_mul_mul_comm, A.parity, B.parity, pow_add]

def J (x : ι → ℂ) (i : ι) : ℂ := A.s i * conj (x (A.p i))

theorem square (x : ι → ℂ) : A.J (A.J x) = (-1:ℂ)^A.d • x := by
  funext i
  simp only [J, map_mul, A.real, A.invol, starRingEnd_self_apply, ← mul_assoc,
    A.parity, Pi.smul_apply, smul_eq_mul]

theorem real_form (h : Even A.d) (x : ι → ℂ) :
    ∃ a b, A.J a = a ∧ A.J b = b ∧ x = a + Complex.I • b := by
  have he : A.J (A.J x) = x := by rw [A.square, h.neg_one_pow, one_smul]
  let a := fun i => (x i + A.J x i) / 2
  let b := fun i => -Complex.I * (x i - A.J x i) / 2
  refine ⟨a,b,?_,?_,?_⟩
  · funext i
    change A.s i * conj ((x (A.p i) + A.J x (A.p i)) / 2) = _
    rw [map_div₀, map_add, map_ofNat, ← mul_div_assoc, mul_add]
    change (A.J x i + A.J (A.J x) i) / 2 = a i
    rw [he,add_comm]
  · funext i
    change A.s i * conj (-Complex.I * (x (A.p i) - A.J x (A.p i)) / 2) = _
    rw [map_div₀, map_mul, map_neg, Complex.conj_I, neg_neg, map_sub, map_ofNat,
      ← mul_div_assoc, mul_left_comm, mul_sub]
    change Complex.I * (A.J x i - A.J (A.J x) i) / 2 = b i
    rw [he]
    unfold b
    ring
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    rw [← mul_div_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I]
    ring

variable [Fintype ι] [Fintype κ]

def g (x y : ι → ℂ) := ∑ i, x i * A.s (A.p i) * y (A.p i)

theorem hermitian (x y : ι → ℂ) : A.g x (A.J y) = ∑ i, x i * conj (y i) := by
  apply sum_congr rfl
  intro i _
  rw [J, A.invol, ← mul_assoc, mul_assoc (x i), A.unit, mul_one]

theorem norm (x : ι → ℂ) : (A.g x (A.J x)).re = ∑ i, Complex.normSq (x i) := by
  rw [A.hermitian]
  simp only [Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_re]

theorem positive (x : ι → ℂ) (hx : A.J x = x) (hn : x ≠ 0) : 0 < (A.g x x).re := by
  have he := A.norm x
  rw [hx] at he
  rw [he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩

theorem tensor_g (u v : ι → ℂ) (x y : κ → ℂ) :
    (A.tensor B).g (fun p => u p.1*x p.2) (fun p => v p.1*y p.2) =
      A.g u v * B.g x y := by
  rw [g, g, g, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [tensor, Equiv.prodCongr_apply, Prod.map]
  ring

end Slot
end Nilsson.Compact

#print axioms Nilsson.Compact.Slot.square
#print axioms Nilsson.Compact.Slot.real_form
#print axioms Nilsson.Compact.Slot.positive
#print axioms Nilsson.Compact.Slot.tensor_g
