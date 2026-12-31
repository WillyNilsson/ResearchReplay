module

public import Nilsson.KugaFormula
public import Nilsson.KugaTraceDual
public import Nilsson.KugaRecognition

/-! The element of End(W) ⊗ End(W) before polarization. Its value
and its stabilizer are independent of any choice of basis. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
variable {I : Type*} [Fintype I] (b : Basis I K T)
open scoped TensorProduct

local notation "E" => End K C
attribute [local instance] finite

def tensor : E ⊗[K] E := (decode K C).symm (projector Q hn)

theorem tensor_formula : tensor Q hn = (finrank K C : K)⁻¹ •
    ∑ i, left Q (b i) ⊗ₜ[K] left Q (qdual Q hn b i) := by
  apply (decode K C).injective
  unfold tensor
  rw [LinearEquiv.apply_symm_apply,map_smul,map_sum]
  ext X : 1
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,decode_apply]
  exact formula Q hn b X

theorem tensor_fix (u : C ≃ₗ[K] C) :
    TensorProduct.congr u.conj u.conj (tensor Q hn) = tensor Q hn ↔ Fix Q hn u := by
  have he : decode K C (tensor Q hn) = projector Q hn :=
    (decode K C).apply_symm_apply _
  constructor
  · intro h X
    have e := decode_conj K C u (tensor Q hn) X
    rwa [h,he] at e
  · intro h
    apply (decode K C).injective
    ext X : 1
    obtain ⟨Y,rfl⟩ := u.conj.surjective X
    rw [decode_conj,he,h]

omit [Fintype I] in
theorem tensor_stabilizer (u : C ≃ₗ[K] C) (P : LinearMap.BilinForm K C)
    (H : Subgroup (C ≃ₗ[K] C)) {J : Type*} (N : Submodule K T)
    (S : I → Submodule K T) (p q : J → End K T) (d : Data Q P H N S p q) :
    u ∈ H ↔ (∀ x y, P (u x) (u y) = P x y) ∧ DoubleComm Q u H ∧
      TensorProduct.congr u.conj u.conj (tensor Q hn) = tensor Q hn := by
  rw [tensor_fix,stabilizer Q hn u P H N S p q d]

end Nilsson.Kuga
