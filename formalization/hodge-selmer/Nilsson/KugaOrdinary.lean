module

public import Nilsson.KugaPlane
public import Nilsson.ZariskiTensor

/-! No assumption on an unknown group on the Clifford module.
The sole group identification is on the original quadratic space. -/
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
open scoped TensorProduct
variable (B : Set (Plane Q))
variable {I J : Type*} (N : Submodule K T) (S : I → Submodule K T)
    (p q : J → End K T)

structure OrthogonalInput : Prop where
  nonempty : B.Nonempty
  polarized : ∀ E ∈ B, Polarized Q E D.toLinearMap
  adj : ∀ j, Paired Q (p j) (q j)
  target : ∀ g, Blocks Q N S p q g ↔ Locus (Subgroup.closure (ordinary Q B)) g

local notation "G" => Subgroup.closure (spins Q B)

def CircleTwo : Prop :=
  ∀ Z : C ⊗[K] C, (∀ E ∈ B, ∀ t : Circle K,
    TensorProduct.congr (spin Q E t) (spin Q E t) Z = Z) → TensorProduct.congr u u Z = Z

variable (h : OrthogonalInput Q D B N S p q)

include h in
omit [CharZero K] [FiniteDimensional K T] in
theorem spin_pairing : ∀ a ∈ G, ∀ x y, D (a x) (a y) = D x y := by
  intro a ha
  have hc : Compatible Q a D.toLinearMap := by
    apply compatible_group Q a _ (spins Q B) _ ha
    rintro u ⟨E,hE,t,rfl⟩
    exact spin_compatible Q E t _ (h.polarized E hE)
  exact hc.polar

def circleHull := hull D G (spin_pairing Q D B N S p q h)

theorem circle_two_iff : FixTwo Q u (circleHull Q D B N S p q h) ↔ CircleTwo Q u B := by
  let ρ := MonoidHom.id (MatrixClosure.GL K C)
  constructor
  · intro hu Z hz
    refine hu Z (fun v hv => fixes_closure (tensorAction ρ ρ) (spins Q B) Z
      (tensor_polynomial ρ ρ standard standard) ?_ v hv)
    rintro a ⟨E,hE,t,rfl⟩
    exact hz E hE t
  · intro hu Z hz
    apply hu Z
    intro E hE t
    exact hz _ (basic (G : Set (MatrixClosure.GL K C)) _ (Subgroup.subset_closure
      (show spin Q E t ∈ spins Q B from ⟨E,hE,t,rfl⟩)))

theorem ordinary_circles (hsq : ∀ a : K, IsSquare a) :
    Circles Q hn D (circleHull Q D B N S p q h) B N S p q where
  nonempty := h.nonempty
  polarized := h.polarized
  adj := h.adj
  source a := Iff.rfl
  target g := by rw [rotation_eq Q hn B hsq]; exact h.target g

theorem four_ordinary [IsAlgClosed K] (h : OrthogonalInput Q D B N S p q) :
    Locus (Subgroup.closure (spins Q B)) u ↔
      CircleTwo Q u B ∧ diagonal u (fourth Q hn D) = fourth Q hn D := by
  have e := four_circles Q hn u D _ B N S p q
    (ordinary_circles Q hn D B N S p q h IsAlgClosed.isSquare)
  rw [circle_two_iff Q u D B N S p q h] at e
  exact e

end Nilsson.Kuga

