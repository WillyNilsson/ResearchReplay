module

public import Nilsson.KugaSign

/-! Equivariance of the vector space identification with the exterior
algebra. Here the identification is Mathlib's contraction construction. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q

def lift (g : T ≃ₗ[K] T) (hg : ∀ t, Q (g t) = Q t) : C →ₐ[K] C :=
  CliffordAlgebra.map (⟨g.toLinearMap,hg⟩ : Q →qᵢ Q)

theorem lift_vector (g : T ≃ₗ[K] T) (hg : ∀ t, Q (g t) = Q t) (t : T) :
    lift Q g hg (ι Q t) = ι Q (g t) :=
  CliffordAlgebra.map_apply_ι _ t

theorem contract_natural (A : C →ₐ[K] C) (g : T ≃ₗ[K] T)
    (hA : ∀ t, A (ι Q t) = ι Q (g t))
    (d d' : Dual K T) (hd : ∀ t, d' (g t) = d t) (z : C) :
    A (CliffordAlgebra.contractLeft d z) = CliffordAlgebra.contractLeft d' (A z) := by
  induction z using CliffordAlgebra.left_induction Q with
  | algebraMap r => rw [A.commutes,contractLeft_algebraMap,contractLeft_algebraMap,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | ι_mul x t hx =>
    rw [contractLeft_ι_mul,map_sub,map_smul,map_mul,map_mul,hA,contractLeft_ι_mul,hd,hx]

variable (g : T ≃ₗ[K] T) (hg : ∀ t, Q (g t) = Q t) [Invertible (2 : K)]

include hg in
theorem assoc_preserved (s t : T) :
    (-Q).associated (g s) (g t) = (-Q).associated s t := by
  change QuadraticMap.associatedHom K (-Q) (g s) (g t) =
    QuadraticMap.associatedHom K (-Q) s t
  rw [QuadraticMap.associated_apply,QuadraticMap.associated_apply,← map_add]
  simp only [_root_.neg_apply,hg]

theorem natural (z : C) :
    equivExterior Q (lift Q g hg z) =
      ExteriorAlgebra.map g.toLinearMap (equivExterior Q z) := by
  let h := changeForm.associated_neg_proof (Q := Q)
  let A : CliffordAlgebra (0 : QuadraticForm K T) →ₐ[K] CliffordAlgebra 0 :=
    ExteriorAlgebra.map g.toLinearMap
  have ha (t : T) : A (ι 0 t) = ι 0 (g t) := ExteriorAlgebra.map_apply_ι _ _
  change changeForm h (lift Q g hg z) = A (changeForm h z)
  induction z using CliffordAlgebra.left_induction Q with
  | algebraMap r => rw [AlgHom.commutes,changeForm_algebraMap,A.commutes]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | ι_mul x t hx =>
    rw [map_mul,lift_vector,changeForm_ι_mul,changeForm_ι_mul,map_sub,map_mul,ha,hx,
      contract_natural 0 A g ha _ ((-Q).associated (g t)) (assoc_preserved Q g hg t)]

theorem natural_symm (z : ExteriorAlgebra K T) :
    lift Q g hg ((equivExterior Q).symm z) =
      (equivExterior Q).symm (ExteriorAlgebra.map g.toLinearMap z) := by
  apply (equivExterior Q).injective
  rw [natural,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end Nilsson.Kuga
