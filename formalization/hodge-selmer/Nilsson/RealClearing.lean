module

public import Nilsson.RealCuts

/-!
# Proposition clearing, in coordinates after cutting the inverses

The input has a pair of free high legs for each cut, with the option
to omit any of the cuts. Geometric realization is only used on the
polynomial expressions (and sums with the determinant tensors).
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealDet

open Finset
open LinearMap (BilinForm)
open RealBounds RealTensor

variable {K U J R : Type*} [Field K] [CharZero K] [AddCommGroup U] [Module K U]
    [CommRing R] [Algebra K R] [Fintype J] [DecidableEq J]
    {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {G : Tests.System K} {M g : Matrices I K}

/-- The geometric input is restricted to the enlarged word. Its
rational algebraic subspace A is closed under addition. For its
elements we need the data to apply Lemma high. -/
structure WordData (G : Tests.System K) (g : Matrices I K) (b : BilinForm K U)
    (R : Type*) [CommRing R] [Algebra K R] where
  B : Block K (Slots I → U) R
  form : ∀ x y, B.g x y = enlarged g b x y
  A : AddSubgroup (Slots I → U)
  realize : ∀ x ∈ A, B.Algebraic G x

variable (roots : ∀ r : K, ∃ t, t*t = r) (D : StringBases M g)

include roots D in
theorem clearing {b : BilinForm K U} (W : WordData G g b R)
    (raw : Legs I → U) (h : polynomial M raw ∈ W.A) :
    SquareSum G (b (contract M raw) (contract M raw)) := by
  obtain ⟨c,hc,he⟩ := D.positive
  have hs := W.B.algebraic_square G roots _ (W.realize _ h)
  rw [W.form, enlarged_polynomial M g D.ordinary, he] at hs
  have hs' := hs.scale _ (inv_pos.mpr hc).le
  rwa [Rat.cast_inv, inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hc.ne')] at hs'

include roots D in
theorem norm {b : BilinForm K U} (W : WordData G g b R)
    (raw : Legs I → U) (h : polynomial M raw ∈ W.A) (χ : testAlgebra G →+* ℝ) :
    0 ≤ χ ⟨b (contract M raw) (contract M raw), (clearing roots D W raw h).mem⟩ :=
  (clearing roots D W raw h).nonnegative χ

/-- An empty contraction is the padding term for the unit scalar. -/
def padding (I : J → Type*) [∀ j, DecidableEq (I j)] (K : Type*) [Field K] :
    Legs I → K := Pi.single (fun _ => none) 1

omit [CharZero K] in
theorem contract_padding (M : Matrices I K) : contract M (padding I K) = 1 := by
  rw [contract, sum_eq_single (fun _ => none)]
  · simp [padding,inverseEntry]
  · intro j _ hj
    rw [padding, Pi.single_eq_of_ne hj, smul_zero]
  · simp

theorem polynomial_padding (M : Matrices I K) (h : ∀ j, IsUnit (M j).det) :
    polynomial M (padding I K) = Delta M := by
  funext a
  rw [polynomial_eq M h, contract_padding, smul_eq_mul, mul_one]

theorem polynomial_add (M : Matrices I K) (h : ∀ j, IsUnit (M j).det)
    (x y : Legs I → U) :
    polynomial M (x+y) = polynomial M x + polynomial M y := by
  funext a
  simp only [Pi.add_apply, polynomial_eq M h, contract, smul_add, sum_add_distrib]

include roots D in
/-- Polarization with the padded unit recovers the scalar in the
test algebra. No division in that algebra is needed beyond ℚ. -/
theorem scalar_mem (W : WordData G g (LinearMap.mul K K) R)
    (raw : Legs I → K) (h : polynomial M raw ∈ W.A) (hδ : Delta M ∈ W.A) :
    contract M raw ∈ testAlgebra G := by
  have hh : polynomial M (raw + padding I K) ∈ W.A := by
    rw [polynomial_add M D.ordinary, polynomial_padding M D.ordinary]
    exact W.A.add_mem h hδ
  have hz : contract M raw * contract M raw ∈ testAlgebra G := (clearing roots D W raw h).mem
  have hz' : contract M (raw + padding I K) * contract M (raw + padding I K) ∈ testAlgebra G :=
    (clearing roots D W _ hh).mem
  have hsum : contract M (raw + padding I K) = contract M raw + 1 := by
    simp only [contract, Pi.add_apply, smul_add, sum_add_distrib]
    exact congrArg (contract M raw + ·) (contract_padding M)
  rw [hsum] at hz'
  have ha : ((1/2:ℚ):K) ∈ testAlgebra G := rational_mem G _
  have hb := (testAlgebra G).mul_mem ha
    ((testAlgebra G).sub_mem ((testAlgebra G).sub_mem hz' hz) (testAlgebra G).one_mem)
  convert hb using 1
  push_cast
  ring

end Nilsson.RealDet

#print axioms Nilsson.RealDet.clearing
#print axioms Nilsson.RealDet.norm
#print axioms Nilsson.RealDet.scalar_mem
