module

public import Nilsson.DescentIntersection

/-! Cyclic modules for subalgebras of endomorphisms. -/
@[expose] public section
noncomputable section
namespace Nilsson.Descent
open Module LinearMap
open scoped TensorProduct

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable (A : Subalgebra K (End K M))

def orbit (x : M) : Submodule K M :=
  A.toSubmodule.map ((LinearMap.id : End K (End K M)).flip x)

def extended (x : E ⊗[K] M) : Submodule E (E ⊗[K] M) :=
  Submodule.span E (Set.range (fun a : A => a.val.baseChange E x))

theorem mem_orbit (x y : M) : y ∈ orbit A x ↔ ∃ a : A, a.val x = y := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨⟨a,ha⟩,h⟩
  · rintro ⟨a,h⟩
    exact ⟨a.val,a.property,h⟩

theorem orbit_self (x : M) : x ∈ orbit A x :=
  (mem_orbit A x x).mpr ⟨1,rfl⟩

theorem orbit_stable (x : M) (a : A) {y : M} (hy : y ∈ orbit A x) :
    a.val y ∈ orbit A x := by
  obtain ⟨b,rfl⟩ := (mem_orbit A x y).mp hy
  exact (mem_orbit A _ _).mpr ⟨a*b,rfl⟩

theorem mem_extended (a : A) (z : E ⊗[K] M) :
    a.val.baseChange E z ∈ extended A z :=
  Submodule.subset_span ⟨a,rfl⟩

theorem extended_self (z : E ⊗[K] M) : z ∈ extended A z := by
  have he := mem_extended A (1 : A) z
  change (1 : End K M).baseChange E z ∈ extended A z at he
  rwa [LinearMap.baseChange_one] at he

theorem extended_stable (a : A) {x z : E ⊗[K] M} (hz : z ∈ extended A x) :
    a.val.baseChange E z ∈ extended A x := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,rfl⟩ := hy
    have e := mem_extended A (a*b) x
    change (a.val * b.val).baseChange E x ∈ extended A x at e
    rwa [LinearMap.baseChange_mul,mul_apply_eq_comp] at e
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a z _ hz => rw [map_smul]; exact (extended A x).smul_mem _ hz

theorem extended_le {x z : E ⊗[K] M} (h : z ∈ extended A x) :
    extended A z ≤ extended A x := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact extended_stable A a h

theorem extend_orbit (E : Type*) [Field E] [Algebra K E] (x : M) :
    (orbit A x).baseChange E = extended A ((1:E) ⊗ₜ[K] x) := by
  apply le_antisymm
  · rw [Submodule.baseChange_le_iff_le_comap]
    intro y hy
    obtain ⟨a,rfl⟩ := (mem_orbit A _ _).mp hy
    exact mem_extended A a ((1:E) ⊗ₜ[K] x)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    dsimp only
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ ((mem_orbit A _ _).mpr ⟨a,rfl⟩)

end Nilsson.Descent
