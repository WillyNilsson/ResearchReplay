module

public import Nilsson.RecognitionGalois
public import Nilsson.KugaOne

/-! Span of rational invariant pairs from a family closed under
coefficient conjugation, the scalar-extension step of the theorem. -/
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

def matrices : Set (Matrix α α K) :=
  {g | ∃ R ∈ B, ∃ t : Circle K, mat b (spin Q R t) = g}

omit [FiniteDimensional K T] [CharZero K] [CharZero k] in
theorem circle_iff {n : ℕ} (x : Tensor k α n) :
    CircleTensor Q B b x ↔ Recognition.base K x ∈ fixed (matrices Q B b) n := by
  constructor
  · intro hx g hg
    obtain ⟨R,hR,t,rfl⟩ := hg
    exact hx R hR t
  · intro hx R hR t
    exact hx _ ⟨R,hR,t,rfl⟩

omit [FiniteDimensional K T] [CharZero K] [CharZero k] in
theorem pairs_defined (hf : FixedField k K) (hg : Conjugates (matrices Q B b) k) :
    PairsDefined Q B b (k:=k) := by
  intro Z hZ
  have he : (pairBasis b).equivFun Z ∈ fixed (matrices Q B b) 2 := by
    rintro g ⟨R,hR,t,rfl⟩
    exact (pair_iff b _ _).mpr (hZ R hR t)
  rw [fixed_descent _ 2 hf hg] at he
  simp only [circle_iff]
  exact he

variable (E : Type*) [Field E] [LinearOrder E] [IsStrictOrderedRing E] [Algebra k E]
    [IsAlgClosed K] {n : ℕ}

theorem one_conjugate (h : OrthogonalInput Q D B N S p q)
    (hf : FixedField k K) (hg : Conjugates (matrices Q B b) k)
    (hπ : ProjectorCoordinates Q hn D b π)
    (hc : Coform (collection Q B b π) G) (hp : Metric (collection Q B b π) G E)
    (x : Tensor k α n) :
    CircleTensor Q B b x ↔ Expression (collection Q B b π) G x :=
  one Q hn D B N S p q b G π E h (pairs_defined Q B b hf hg) hπ hc hp x

end Nilsson.Kuga

