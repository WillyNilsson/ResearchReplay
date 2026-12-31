module

public import Nilsson.RecognitionPair
public import Nilsson.KugaInvariant

/-! Entering the geometric coordinate equations from the rational
collection of Hodge tensors in two and four slots. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
local notation "Aut" => (C ≃ₗ[K] C)

variable (u v : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q)

variable (D : CliffordAlgebra Q ≃ₗ[K] Dual K (CliffordAlgebra Q))
open MatrixClosure
attribute [local instance] finite
open scoped TensorProduct Matrix
variable (B : Set (Plane Q))
variable {I J : Type*} (N : Submodule K T) (S : I → Submodule K T)
    (p q : J → End K T)
open Recognition
variable {k α : Type*} [Field k] [CharZero k] [Algebra k K] [Fintype α] [DecidableEq α]
    (b : Basis α K (CliffordAlgebra Q)) (F : Family k α) (G : Matrix α α k)
local notation "CC" => C ⊗[K] C

def Defined (n : ℕ) (z : Tensor K α n) : Prop :=
  z ∈ Submodule.span K (Recognition.base K '' F n)

structure RationalTests : Prop where
  two : ∀ Z : CC, (∀ E ∈ B, ∀ t : Circle K,
    TensorProduct.congr (spin Q E t) (spin Q E t) Z = Z) →
    Defined F 2 ((pairBasis b).equivFun Z)
  four : Defined F 4 ((fourBasis b).equivFun (fourth Q hn D))

omit [FiniteDimensional K T] [CharZero K] [CharZero k] [DecidableEq α] in
theorem defined_fixed {n : ℕ} (g : Matrix α α K) (hg : Recognition.Fix F g)
    (z : Tensor K α n) (hz : Defined F n z) : power g n *ᵥ z = z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    exact hg n v hv
  | zero => rw [Matrix.mulVec_zero]
  | add x y _ _ hx hy => rw [Matrix.mulVec_add,hx,hy]
  | smul a x _ hx => rw [Matrix.mulVec_smul,hx]

omit [CharZero k] in
theorem rational_stabilizer (r : RationalTests Q hn D B b F)
    (hg : Recognition.Fix F (mat b u)) : Tests Q hn u D B := by
  constructor
  · intro Z hZ
    exact (pair_iff b u Z).mp (defined_fixed F _ hg _ (r.two Z hZ))
  · exact (four_iff b u _).mp (defined_fixed F _ hg _ r.four)

end Nilsson.Kuga

