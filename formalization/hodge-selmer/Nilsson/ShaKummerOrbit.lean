module

public import Nilsson.ShaKummerTrace
public import Mathlib.FieldTheory.PrimitiveElement

/-! Congruence of the two trace forms determines the original monic
polynomial. This holds for split and anisotropic first forms alike. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open Matrix Algebra Module IntermediateField

namespace Pencil
variable {k B : Type*} [Field k] [Field B] [Algebra k B]

theorem invariant {ι : Type*} [Fintype ι] [DecidableEq ι] (A D U : Matrix ι ι k)
    (hu : IsUnit U.det) :
    (-(Uᵀ * A * U)⁻¹ * (Uᵀ * D * U)).charpoly = (-A⁻¹ * D).charpoly := by
  have he : -(Uᵀ * A * U)⁻¹ * (Uᵀ * D * U) = U⁻¹ * (-A⁻¹ * D) * U := by
    simp only [Matrix.mul_inv_rev,neg_mul,mul_neg,Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ (Matrix.isUnit_det_transpose _ hu)]
  rw [he,charpoly_mul_comm,← Matrix.mul_assoc,Matrix.mul_nonsing_inv U hu,one_mul]

variable [FiniteDimensional k B] [Algebra.IsSeparable k B]

theorem orbit (p : PowerBasis k B) (four : finrank k B = 4) (α : B) (ne : α ≠ 0)
    (sq : IsSquare (norm k α)) (U : Matrix (Fin p.dim) (Fin p.dim) k) (hu : IsUnit U.det) :
    (-(Uᵀ * first p α * U)⁻¹ * (Uᵀ * second p α * U)).charpoly = minpoly k p.gen := by
  rw [invariant _ _ _ hu]
  exact (quaternary p four α ne sq).2.2.2.2

end Pencil

namespace Action
open Pencil
variable {E k L : Type*} [AddCommGroup E] [Module F E] [Fintype E]
  [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
  {M : Plane E}

theorem kummer_pencil (A : Action Gal(L/k) M) (x y : Gal(L/k) → E)
    (γ : Gal(L/k) → F) (hx : A.Cocycle x) (hy : A.Cocycle y) (hγ : A.Gamma x y γ)
    (fixed : ∀ z, (∀ g, A.ρ g z = z) → z = 0)
    (hi : LinearIndependent F ![A.cls x hx,A.cls y hy]) (hn : (-1 : L) ≠ 1)
    (a : E) :
    let B := fixedField (A.stab x hx a)
    Nonempty (PowerBasis k B) ∧
      ∃ (u : E → L) (α : B), A.Lift x y γ (Kummer.galois k L hn) u ∧
        (α : L) = u a ^ 2 ∧ (∀ c : k, ∀ z : B, α ≠ algebraMap k B c * z ^ 2) ∧
        ∀ p : PowerBasis k B, p.dim = 4 ∧
          (first p α).IsSymm ∧ (second p α).IsSymm ∧
          IsUnit (first p α).det ∧ IsSquare (first p α).det ∧
          ∀ U : Matrix (Fin p.dim) (Fin p.dim) k, IsUnit U.det →
            (-(Uᵀ * first p α * U)⁻¹ * (Uᵀ * second p α * U)).charpoly = minpoly k p.gen := by
  obtain ⟨u,_,hu,h⟩ := A.quartic_kummer x y γ hx hy hγ fixed hi hn
  obtain ⟨hf,α,hα,hz,hnorm,hsc,_⟩ := h a
  let B := fixedField (A.stab x hx a)
  have := Algebra.isSeparable_tower_bot_of_isSeparable k B L
  refine ⟨⟨Field.powerBasisOfFiniteOfSeparable k B⟩,u,α,hu,hα,hsc,fun p => ?_⟩
  obtain ⟨ha,hb,hc,hd,_⟩ := quaternary p hf α hz hnorm
  exact ⟨p.finrank.symm.trans hf,ha,hb,hc,hd,orbit p hf α hz hnorm⟩

end Action
end Nilsson.ShaBase
end
