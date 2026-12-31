module

public import Nilsson.RealClearing
public import Nilsson.HodgePairing

/-!
# Rational scalar on a Lefschetz string

Take a = n-r and j steps from the primitive generator. The coefficients
of the lift in the basis L^i v z^(j-i) are characterized by evaluation
at −L and vanishing under (L+z)^(a+l+1). The latter equations correspond
to L^(a+j+1+t) v z^(l-t) for 0 ≤ t < j.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealDet

open Finset Matrix Hodge

namespace String

variable {K : Type*} [Field K] [CharZero K] {a l j : ℕ}

def Primitive (a l j : ℕ) (u : Fin (j+1) → K) : Prop :=
  (∑ i, (-1:ℚ)^(j-i.val) • u i) = 1 ∧
  ∀ t : Fin j, (∑ i, ((a+l+1).choose (a+j+1+t.val-i.val) : ℚ) • u i) = 0

def coefficient (a l j : ℕ) (u : Fin (j+1) → K) : K :=
  ∑ i, ((a+l).choose (a+j-i.val) : ℚ) • u i

/-- Rational retraction followed by extension leaves every rational
linear constraint unchanged. -/
theorem project {ι : Type*} [Fintype ι] (m : ι → ℚ) (u : ι → K) (q : ℚ)
    (h : (∑ i, m i • u i) = (q:K)) :
    (∑ i, m i • (rationalPart K (u i) : K)) = (q:K) := by
  have he := congrArg (rationalPart K) h
  rw [map_sum, rationalPart_cast] at he
  simp only [map_smul, smul_eq_mul] at he
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.smul_def] using congrArg (Rat.cast (K:=K)) he

theorem coordinates {u : Fin (j+1) → K} (hu : Primitive a l j u)
    (uniq : ∀ v, Primitive a l j v → v = u) :
    (fun i => (rationalPart K (u i) : K)) = u := by
  apply uniq
  constructor
  · rw [← Rat.cast_one (α:=K)]
    exact project _ _ _ (by rw [Rat.cast_one]; exact hu.1)
  · intro t
    rw [← Rat.cast_zero (α:=K)]
    exact project _ _ _ (by rw [Rat.cast_zero]; exact hu.2 t)

/-- The coefficient of L^(a+j) v in [z^l] h^(a+l) applied to the
primitive lift descends to ℚ by uniqueness. -/
theorem coefficient_rat {u : Fin (j+1) → K} (hu : Primitive a l j u)
    (uniq : ∀ v, Primitive a l j v → v = u) :
    ∃ c : ℚ, coefficient a l j u = (c:K) := by
  refine ⟨coefficient a l j (fun i => rationalPart K (u i)), ?_⟩
  conv_lhs => rw [← coordinates hu uniq]
  simp only [coefficient, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.smul_def]

theorem coefficient_zero {u : Fin 1 → K} (hu : Primitive a l 0 u) :
    coefficient a l 0 u = ((a+l).choose l : K) := by
  have h : u 0 = 1 := by simpa using hu.1
  have he : (a+l).choose a = (a+l).choose l := by
    simpa using (Nat.choose_symm (show a ≤ a+l by omega)).symm
  simp [coefficient, h, he, Rat.smul_def]

end String

variable {K J : Type*} [Field K] [CharZero K] {I : J → Type*}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- A basis of low strings and the two hard Lefschetz isomorphisms.
Each column is specified by the primitive equations, without rational
coefficients of the lift or a prescribed eigenvalue. -/
structure Lifts (M g : Matrices I K) where
  modified : Matrices I K
  basis : Matrices I K
  ordinary : ∀ k, IsUnit (M k).det
  invertible : ∀ k, IsUnit (basis k).det
  iso : ∀ k, IsUnit (modified k).det
  sign : J → ℕ
  pairing : ∀ k, g k = slotForm (modified k) (sign k)
  a : J → ℕ
  l : J → ℕ
  j : ∀ k, I k → ℕ
  u : ∀ k i, Fin (j k i+1) → K
  primitive : ∀ k i, String.Primitive (a k) (l k) (j k i) (u k i)
  uniqueness : ∀ k i v, String.Primitive (a k) (l k) (j k i) v → v = u k i
  column : ∀ k i r, (modified k * basis k) r i =
    (M k * basis k) r i * String.coefficient (a k) (l k) (j k i) (u k i)

namespace Lifts

variable {M g : Matrices I K} (D : Lifts M g)

theorem nonzero (k : J) (i : I k) :
    String.coefficient (D.a k) (D.l k) (D.j k i) (D.u k i) ≠ 0 := by
  intro hc
  let A := D.modified k * D.basis k
  have hu : IsUnit A.det := by
    rw [show A = _ from rfl, det_mul]
    exact (D.iso k).mul (D.invertible k)
  have he : (A⁻¹*A) i i = (1 : Matrix (I k) (I k) K) i i := congrArg (fun m : Matrix (I k) (I k) K => m i i) (Matrix.nonsing_inv_mul A hu)
  have hz : ∀ r, A r i = 0 := by intro r; exact (D.column k i r).trans (by rw [hc, mul_zero])
  simp only [Matrix.mul_apply, hz, mul_zero, sum_const_zero, one_apply_eq] at he
  exact zero_ne_one he

/-- Lemma strings in the displayed homogeneous string coordinates. -/
def strings : StringBases M g := by
  choose c hc using fun k i => String.coefficient_rat (D.primitive k i) (D.uniqueness k i)
  refine ⟨D.modified, D.basis, D.ordinary, D.invertible, D.sign, D.pairing, c, ?_, ?_⟩
  · intro k i h
    exact D.nonzero k i ((hc k i).trans (by rw [h, Rat.cast_zero]))
  · intro k
    ext r i
    rw [D.column k i r, hc, Matrix.mul_diagonal]

end Lifts
end Nilsson.RealDet

#print axioms Nilsson.RealDet.String.coordinates
#print axioms Nilsson.RealDet.String.coefficient_zero
#print axioms Nilsson.RealDet.Lifts.strings
