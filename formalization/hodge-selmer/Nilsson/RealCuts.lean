module

public import Nilsson.RealVolume
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Simultaneous clearing of arbitrary finite inverse contractions

The cut index family permits unrelated dimensions and repeated slots.
For each inverse the extra option none means that this summand omitted
that inverse. The same determinant factor is appended in both cases.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealDet

open Finset
open LinearMap (BilinForm)
open RealBounds

variable {K U J : Type*} [Field K] [CharZero K] [AddCommGroup U] [Module K U]
    [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

abbrev Legs (I : J → Type*) := ∀ j, Option (I j × I j)
abbrev Slots (I : J → Type*) := ∀ j, Atom (I j)

def inverseEntry {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) :
    Option (ι × ι) → K
  | none => 1
  | some (i,j) => M⁻¹ j i

def polynomialEntry {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K)
    (a : Atom ι) : Option (ι × ι) → K
  | none => delta M a
  | some (i,j) => cleared M (Pi.single i 1) (Pi.single j 1) a.1 a.2

theorem entry_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K)
    (h : IsUnit M.det) (a : Atom ι) (i : Option (ι × ι)) :
    polynomialEntry M a i = delta M a * inverseEntry M i := by
  rcases i with _|⟨k,l⟩
  · rw [polynomialEntry, inverseEntry, mul_one]
  rw [polynomialEntry, inverseEntry, cleared_single M h, delta, mul_comm]

abbrev Matrices (I : J → Type*) (K : Type*) := ∀ j, Matrix (I j) (I j) K

def Delta (M : Matrices I K) (a : Slots I) := ∏ j, delta (M j) (a j)

def contract (M : Matrices I K) (raw : Legs I → U) : U :=
  ∑ v : Legs I, (∏ j, inverseEntry (M j) (v j)) • raw v

def polynomial (M : Matrices I K) (raw : Legs I → U) (a : Slots I) : U :=
  ∑ v : Legs I, (∏ j, polynomialEntry (M j) (a j) (v j)) • raw v

/-- Each column of the inverse-free result is the corresponding
coordinate of Δ times the original contracted tensor. -/
theorem polynomial_eq (M : Matrices I K) (h : ∀ j, IsUnit (M j).det)
    (raw : Legs I → U) (a : Slots I) :
    polynomial M raw a = Delta M a • contract M raw := by
  rw [polynomial, contract, Finset.smul_sum]
  apply sum_congr rfl
  intro v _
  simp_rw [entry_eq _ (h _)]
  rw [prod_mul_distrib, mul_smul]
  rfl

/-- Ordinary tensor product pairing on the enlarged high word. -/
def enlarged (g : Matrices I K) (b : BilinForm K U) (x y : Slots I → U) : K :=
  ∑ a : Slots I, ∑ c : Slots I, (∏ j, pairing (g j) (a j) (c j)) * b (x a) (y c)

omit [CharZero K] in
theorem enlarged_delta (M g : Matrices I K) (b : BilinForm K U) (x y : U) :
    enlarged g b (fun a => Delta M a • x) (fun c => Delta M c • y) =
      (∏ j, square (M j) (g j)) * b x y := by
  have he : (∏ j, square (M j) (g j)) =
      ∑ a : Slots I, ∑ c : Slots I,
        ∏ j, (delta (M j) (a j) * delta (M j) (c j) * pairing (g j) (a j) (c j)) := by
    unfold square
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro a _
    exact Fintype.prod_sum _
  rw [enlarged, he, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  apply sum_congr rfl
  intro c _
  rw [prod_mul_distrib, prod_mul_distrib, map_smul b, LinearMap.smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul, Delta, Delta]
  ring

theorem enlarged_polynomial (M g : Matrices I K) (h : ∀ j, IsUnit (M j).det)
    (b : BilinForm K U) (raw : Legs I → U) :
    enlarged g b (polynomial M raw) (polynomial M raw) =
      (∏ j, square (M j) (g j)) * b (contract M raw) (contract M raw) := by
  rw [show polynomial M raw = fun a => Delta M a • contract M raw from
    funext (polynomial_eq M h raw)]
  exact enlarged_delta _ _ _ _ _

/-- One basis of strings for every occurrence of an inverse. `M`
is the tensor of the ordinary Lefschetz map M₀. The form matrix g
is defined using the modified Lefschetz map. -/
structure StringBases (M g : Matrices I K) where
  modified : Matrices I K
  basis : Matrices I K
  ordinary : ∀ j, IsUnit (M j).det
  invertible : ∀ j, IsUnit (basis j).det
  sign : J → ℕ
  pairing : ∀ j, g j = slotForm (modified j) (sign j)
  ratio : ∀ j, I j → ℚ
  nonzero : ∀ j i, ratio j i ≠ 0
  strings : ∀ j, modified j * basis j = M j * basis j *
    Matrix.diagonal (fun i => (ratio j i : K))

omit [DecidableEq J] in
theorem StringBases.positive {M g : Matrices I K} (data : StringBases M g) :
    ∃ c : ℚ, 0 < c ∧ (∏ j, square (M j) (g j)) = (c:K) := by
  choose r hr he using fun j => volume_positive (M j) (data.modified j) (data.basis j)
    (data.sign j) (data.ordinary j) (data.invertible j) (data.ratio j) (data.nonzero j)
    (data.strings j)
  refine ⟨∏ j, r j, prod_pos (fun j _ => hr j), ?_⟩
  rw [Rat.cast_prod]
  apply prod_congr rfl
  intro j _
  rw [data.pairing, he]

end Nilsson.RealDet

#print axioms Nilsson.RealDet.polynomial_eq
#print axioms Nilsson.RealDet.enlarged_polynomial
#print axioms Nilsson.RealDet.StringBases.positive
