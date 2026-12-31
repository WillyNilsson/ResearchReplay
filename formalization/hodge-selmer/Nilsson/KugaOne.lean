module

public import Nilsson.KugaGeneration

/-! The exact generating family for the single projector test. -/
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
    (b : Basis α K (CliffordAlgebra Q)) (G : Matrix α α k)
local notation "CC" => C ⊗[K] C
variable (π : Tensor k α 4)

inductive Source : ∀ n : ℕ, Tensor k α n → Prop
  | pair (x : Tensor k α 2) : CircleTensor Q B b x → Source 2 x
  | four : Source 4 π

def collection : Family k α := fun n => {x | Source Q B b π n x}

def PairsDefined : Prop :=
  ∀ Z : CC, (∀ R ∈ B, ∀ t : Circle K, TensorProduct.congr (spin Q R t) (spin Q R t) Z = Z) →
    (pairBasis b).equivFun Z ∈ Submodule.span K
      (Recognition.base K '' {x : Tensor k α 2 | CircleTensor Q B b x})

def ProjectorCoordinates : Prop :=
  Recognition.base K π = (fourBasis b).equivFun (fourth Q hn D)

omit [CharZero k] in
theorem rational_source (ht : PairsDefined Q B b (k:=k))
    (hf : ProjectorCoordinates Q hn D b π) :
    RationalTests Q hn D B b (collection Q B b π) where
  two Z hZ := by
    apply Submodule.span_mono _ (ht Z hZ)
    rintro z ⟨x,hx,rfl⟩
    exact ⟨x,Source.pair x hx,rfl⟩
  four := Submodule.subset_span ⟨π,Source.four,hf⟩

omit [CharZero k] in
theorem collection_fixed (hp : ∀ R ∈ B, Polarized Q R D.toLinearMap)
    (hf : ProjectorCoordinates Q hn D b π) :
    ∀ R ∈ B, ∀ t : Circle K, Recognition.Fix (collection Q B b π) (mat b (spin Q R t)) := by
  intro R hR t n x hx
  change Source Q B b π n x at hx
  cases hx with
  | pair y hy => exact hy R hR t
  | four =>
    rw [show Recognition.base K π = _ from hf]
    exact (four_iff b _ _).mpr (test_generators Q hn D B hp R hR t).2

variable (E : Type*) [Field E] [LinearOrder E] [IsStrictOrderedRing E] [Algebra k E]
    [IsAlgClosed K] {n : ℕ}

theorem one (h : OrthogonalInput Q D B N S p q)
    (ht : PairsDefined Q B b (k:=k)) (hf : ProjectorCoordinates Q hn D b π)
    (hc : Coform (collection Q B b π) G) (hp : Metric (collection Q B b π) G E)
    (x : Tensor k α n) :
    CircleTensor Q B b x ↔ Expression (collection Q B b π) G x :=
  generate_iff Q hn D B N S p q b _ G E h (rational_source Q hn D B b π ht hf) hc hp
    (collection_fixed Q hn D B b π h.polarized hf) x

end Nilsson.Kuga

