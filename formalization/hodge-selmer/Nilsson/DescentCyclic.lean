module

public import Nilsson.DescentRestriction

/-! The rational descent step of the single-class corollary. A generator
in a specified linear section after extension supplies a generator in
the original section. Both generators produce the entire same orbit. -/
@[expose] public section
noncomputable section
namespace Nilsson.Descent
open Module LinearMap
open scoped TensorProduct

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable (A : Subalgebra K (End K M))
variable [Infinite K] [FiniteDimensional K M] (x : M) (S : Submodule K M)
local notation "R" => orbit A x
local notation "N" => (orbit A x ⊓ S : Submodule K M)

theorem cyclic (z : E ⊗[K] M) (hz : z ∈ S.baseChange E)
    (he : extended A z = extended A ((1:E) ⊗ₜ[K] x)) :
    ∃ y ∈ S, orbit A y = R := by
  rw [← extend_orbit] at he
  have hm : z ∈ (N).baseChange E := by
    rw [meet_extend,← he]
    exact ⟨extended_self A z,hz⟩
  obtain ⟨w,rfl⟩ := hm
  let b := finBasis K A
  have hs := (spans_extension A x S b w).mpr he
  obtain ⟨y,hy⟩ := descend (fun i => restrict A x S (b i)) w hs
  exact ⟨y.val,y.property.2,(spans_iff A x S b y).mp hy⟩

theorem descent (z : E ⊗[K] M) (hz : z ∈ S.baseChange E)
    (h₁ : z ∈ extended A ((1:E) ⊗ₜ[K] x)) (h₂ : (1:E) ⊗ₜ[K] x ∈ extended A z) :
    ∃ y ∈ S, ∃ a b : A, a.val x = y ∧ b.val y = x := by
  obtain ⟨y,hs,hy⟩ := cyclic A x S z hz (le_antisymm (extended_le A h₁) (extended_le A h₂))
  have h₃ : y ∈ R := by rw [← hy]; exact orbit_self A y
  have h₄ : x ∈ orbit A y := by rw [hy]; exact orbit_self A x
  obtain ⟨a,ha⟩ := (mem_orbit A x y).mp h₃
  obtain ⟨b,hb⟩ := (mem_orbit A y x).mp h₄
  exact ⟨y,hs,a,b,ha,hb⟩

end Nilsson.Descent

