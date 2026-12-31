module

public import Nilsson.KugaProducts
public import Nilsson.KugaGenerated

/-! Taking the projected set commutes with generation of the abstract
group. The action on vectors is defined on the whole group. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q

variable (U : Set (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))

theorem projection_words (h : ∀ a ∈ U, ∃ f, Action Q a f)
    (u : C ≃ₗ[K] C) (hu : u ∈ Subgroup.closure U) :
    ∃ g ∈ Subgroup.closure (projectedSet Q U), Action Q u g := by
  induction hu using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨g,hg⟩ := h a ha
    exact ⟨g,Subgroup.subset_closure (show g ∈ projectedSet Q U from ⟨a,ha,hg⟩),hg⟩
  | one => exact ⟨1,Subgroup.one_mem _,Action.identity Q⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g,hg,eg⟩ := ha
    obtain ⟨f,hf,ef⟩ := hb
    exact ⟨g*f,Subgroup.mul_mem _ hg hf,Action.product Q a b g f eg ef⟩
  | inv a _ ha =>
    obtain ⟨g,hg,eg⟩ := ha
    exact ⟨g⁻¹,Subgroup.inv_mem _ hg,Action.inverse Q a g eg⟩

theorem projection_lift (g : T ≃ₗ[K] T) (hg : g ∈ Subgroup.closure (projectedSet Q U)) :
    g ∈ projectedSet Q (Subgroup.closure U) := by
  induction hg using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨u,hu,ha⟩ := hf
    exact ⟨u,Subgroup.subset_closure hu,ha⟩
  | one => exact ⟨1,Subgroup.one_mem _,Action.identity Q⟩
  | mul f r _ _ hf hr =>
    obtain ⟨a,ha,ea⟩ := hf
    obtain ⟨b,hb,eb⟩ := hr
    exact ⟨a*b,Subgroup.mul_mem _ ha hb,Action.product Q a b f r ea eb⟩
  | inv f _ hf =>
    obtain ⟨a,ha,ea⟩ := hf
    exact ⟨a⁻¹,Subgroup.inv_mem _ ha,Action.inverse Q a f ea⟩

variable [CharZero K] [FiniteDimensional K T] (hn : Regular Q)

include hn in
theorem projection_group (h : ∀ a ∈ U, ∃ f, Action Q a f) :
    projectedSet Q (Subgroup.closure U) = ↑(Subgroup.closure (projectedSet Q U)) := by
  ext g
  refine ⟨?_,projection_lift Q U g⟩
  rintro ⟨u,hu,ha⟩
  obtain ⟨f,hf,he⟩ := projection_words Q U h u hu
  rw [Action.unique Q hn u ha he]
  exact hf

end Nilsson.Kuga

