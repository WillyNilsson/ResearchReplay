module

public import Nilsson.RecognitionReduced
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Displacements of a vector satisfy the independent-copy identity
when the quotient of the two matrices factors through the same algebra. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix
open scoped TensorProduct

variable {K A B J : Type*} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]
variable [Fintype J] (g : Matrix J J A) (v : J → K)

def base (A : Type*) [CommRing A] [Algebra K A] (x : J → K) : J → A :=
  algebraMap K A ∘ x

def displacement : J → A := g *ᵥ base A v - base A v

omit [Fintype J] in
theorem base_map (f : A →ₐ[K] B) :
    f ∘ base A v = base B v := funext (fun i => f.commutes (v i))

theorem displacement_map (f : A →ₐ[K] B) :
    f ∘ displacement g v = displacement (g.map f) v := by
  ext j
  change f.toRingHom ((g *ᵥ base A v) j - base A v j) = _
  rw [map_sub,RingHom.map_mulVec]
  have e : f.toRingHom ∘ base A v = base B v := base_map v f
  rw [e]
  exact congrArg (_ - ·) (f.commutes (v j))

theorem scalar_row_map (f : A →ₐ[K] B) (x : J → K) :
    f (row (displacement g v) x) = base B x ⬝ᵥ displacement (g.map f) v := by
  change f.toRingHom (base A x ⬝ᵥ displacement g v) = _
  rw [RingHom.map_dotProduct]
  change (f ∘ base A x) ⬝ᵥ (f ∘ displacement g v) = _
  rw [base_map,displacement_map]

def first (K A : Type*) [Field K] [CommRing A] [Algebra K A] : A →ₐ[K] A ⊗[K] A :=
  Algebra.TensorProduct.includeLeft

def second (K A : Type*) [Field K] [CommRing A] [Algebra K A] : A →ₐ[K] A ⊗[K] A :=
  Algebra.TensorProduct.includeRight

theorem independent (f : A →ₐ[K] A ⊗[K] A)
    (e : g.map (second K A) * g.map f = g.map (first K A)) :
    Independent (displacement g v) K := by
  let r := g.map (second K A)
  intro x
  refine ⟨f,base _ x ᵥ* r,?_⟩
  change first K A (row (displacement g v) x) - second K A (row (displacement g v) x) =
    (base _ x ᵥ* r) ⬝ᵥ (f ∘ displacement g v)
  rw [scalar_row_map,scalar_row_map,displacement_map,← dotProduct_mulVec,
    ← dotProduct_sub,displacement,displacement,displacement,mulVec_sub,mulVec_mulVec]
  unfold r
  rw [e,sub_sub_sub_cancel_right]

end Nilsson.Recognition

