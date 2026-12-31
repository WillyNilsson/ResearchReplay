module

public import Nilsson.RealStrings

/-!
# One real character for all augmented tensor norms

All norm witnesses use the same geometric system. They may use
different words, products, cuts, inverses and choices of polarization.
-/

@[expose] public section
noncomputable section
namespace Nilsson.RealDet

open RealBounds Tests
open LinearMap (BilinForm)

variable {K : Type*} [Field K] [CharZero K] (G : System K)

/-- A norm witness specifies a tensor after replacing the inverses by
pairs of free high legs, and the geometric data for the polynomial
expression on the enlarged word. -/
structure AugmentedNorm (q : K) where
  J : Type
  [finite : Fintype J]
  [dec : DecidableEq J]
  I : J → Type
  [size : ∀ j, Fintype (I j)]
  [choice : ∀ j, DecidableEq (I j)]
  U : Type
  [group : AddCommGroup U]
  [mod : Module K U]
  R : Type
  [ring : CommRing R]
  [alg : Algebra K R]
  b : BilinForm K U
  M : Matrices I K
  g : Matrices I K
  D : Lifts M g
  W : WordData G g b R
  raw : Legs I → U
  algebraic : polynomial M raw ∈ W.A
  value : q = b (contract M raw) (contract M raw)

theorem augmented_square (roots : ∀ r : K, ∃ t, t*t = r)
    {q : K} (P : AugmentedNorm G q) : SquareSum G q := by
  let := P.finite
  let := P.dec
  let := P.size
  let := P.choice
  let := P.group
  let := P.mod
  let := P.ring
  let := P.alg
  rw [P.value]
  exact clearing roots P.D.strings P.W P.raw P.algebraic

/-- Propositions choice, clearing and equation norm together. The
character is chosen once, before the universally quantified witnesses. -/
theorem character_norm (roots : ∀ r : K, ∃ t, t*t = r)
    (build : ∀ (n : ℕ), 0 < n → ∀ (X : Space K), G.obj X → Ready X →
      ∀ y : Fin n → K, (∀ j, HasTest X (y j)) → Nonempty (Proper.RealizedJoint y))
    (bundles : ∀ y ∈ values G, ∃ (a α : ℚ) (d l : ℕ), 0 < α ∧
      Nonempty (Case G a α d l y) ∧ Nonempty (Case G a (-α) d l y)) :
    ∃ χ : testAlgebra G →+* ℝ, ∀ q : K, AugmentedNorm G q →
      ∃ x : testAlgebra G, x.val = q ∧ IsSumSq x ∧ 0 ≤ χ x := by
  obtain ⟨χ⟩ := character G roots build bundles
  refine ⟨χ, fun q P => ?_⟩
  obtain ⟨x,hx,hs⟩ := augmented_square G roots P
  exact ⟨x,hx,hs,Character.map_sos_nonneg χ hs⟩

end Nilsson.RealDet

#print axioms Nilsson.RealDet.augmented_square
#print axioms Nilsson.RealDet.character_norm
