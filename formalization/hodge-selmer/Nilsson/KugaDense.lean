module

public import Nilsson.KugaClosure

/-! A density version of the Kuga–Satake stabilizer theorem. Neither
surjectivity on group points nor algebraic closure of the coefficient
field is required. -/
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
variable (H : Subgroup (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))
variable {I J : Type*} (N : Submodule K T) (S : I → Submodule K T)
    (p q : J → End K T)

/-- The classified equations for the orthogonal image need only
describe its Zariski closure. -/
structure DenseData : Prop where
  closed : Closed (H : Set Aut)
  neg : LinearEquiv.neg K ∈ H
  sym : ∀ a ∈ H, Compatible Q a D.toLinearMap
  proj : Projects Q H
  adj : ∀ j, Paired Q (p j) (q j)
  contained : ∀ g, Image Q H g → Blocks Q N S p q g
  dense : DenseIn {f | Image Q H f} {f | Blocks Q N S p q f}

theorem four_dense (d : DenseData Q D H N S p q) :
    u ∈ H ↔ FixTwo Q u H ∧ diagonal u (fourth Q hn D) = fourth Q hn D := by
  have hH : ∀ v ∈ H, ∀ x y, D (v x) (v y) = D x y := fun v hv => (d.sym v hv).polar
  rw [two_iff Q u D H hH]
  unfold fourth
  constructor
  · intro hu
    obtain ⟨g,ha⟩ := d.proj u hu
    refine ⟨⟨hH u hu,fun _ e => e u hu⟩,(four_fix D u (hH u hu) _).mpr ?_⟩
    exact (tensor_fix Q hn u).mpr (Action.fix Q hn u ha)
  rintro ⟨⟨hp,hc⟩,hf⟩
  have hfix := (tensor_fix Q hn u).mp ((four_fix D u hp _).mp hf)
  obtain ⟨g,⟨ha,hg⟩,_⟩ := (recognize Q hn u).mp hfix
  have hu := DoubleComm.compatible Q u D.toLinearMap H d.sym hc hp
  apply closure_lift Q hn u D H d.closed d.neg d.sym hu g ha
  apply d.dense
  refine ⟨hg,?_,?_,?_⟩
  · intro t ht
    exact vector Q hn u H g d.proj hc ha (fun f e => (d.contained f e).2.1 t ht)
  · intro i
    exact subspace Q u H g (S i) d.proj hc ha
      (fun f e => (d.contained f e).2.2.1 i)
  · intro j
    exact cm_recover Q hn (p j) (q j) g H u (d.adj j) d.proj hc ha
      (fun f e => (d.contained f e).2.2.2 j)

end Nilsson.Kuga
