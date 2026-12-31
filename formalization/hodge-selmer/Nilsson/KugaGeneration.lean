module

public import Nilsson.KugaRational
public import Nilsson.RecognitionPolynomial

/-! Generation over the ground field in every length. This uses the
proved tensor recognition result, under the plane classification,
scalar descent of the two test spaces and a degree-one metric. -/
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

variable (E : Type*) [Field E] [LinearOrder E] [IsStrictOrderedRing E] [Algebra k E]
    [IsAlgClosed K] {n : ℕ}

def CircleTensor (x : Tensor k α n) : Prop :=
  ∀ R ∈ B, ∀ t : Circle K, power (mat b (spin Q R t)) n *ᵥ Recognition.base K x =
    Recognition.base K x

omit [CharZero k] in
theorem geometric_fix (h : OrthogonalInput Q D B N S p q)
    (r : RationalTests Q hn D B b F) (hc : Coform F G)
    (x : Tensor k α n) (hx : CircleTensor Q B b x) : GeometricFix F x K := by
  intro g hg
  obtain ⟨a,ha,ha'⟩ := inverse_exists F g (Coform.perfect F G hc) hg
  obtain ⟨u,rfl⟩ := mat_of_inverse b g a ha ha'
  have hu := rational_stabilizer Q hn u D B b F r hg
  have he := (test_recognition Q hn D B N S p q (representation b n)
    h (poly_power b n) (Recognition.base K x)).mp hx u hu
  exact he

theorem generate (h : OrthogonalInput Q D B N S p q)
    (r : RationalTests Q hn D B b F) (hc : Coform F G) (hp : Metric F G E)
    (x : Tensor k α n) (hx : CircleTensor Q B b x) : Expression F G x :=
  (tensor_recognition F G E K hc hp x).mp (geometric_fix Q hn D B N S p q b F G h r hc x hx)

theorem generate_iff (h : OrthogonalInput Q D B N S p q)
    (r : RationalTests Q hn D B b F) (hc : Coform F G) (hp : Metric F G E)
    (hF : ∀ R ∈ B, ∀ t : Circle K, Recognition.Fix F (mat b (spin Q R t)))
    (x : Tensor k α n) : CircleTensor Q B b x ↔ Expression F G x := by
  refine ⟨generate Q hn D B N S p q b F G E h r hc hp x,?_⟩
  intro he R hR t
  exact (tensor_recognition F G E K hc hp x).mpr he _ (hF R hR t)

end Nilsson.Kuga

