module

public import Nilsson.WaveMetric

/-! Elementary harmonic representatives, including degree-by-degree lifts.
The only dimension argument is rank-nullity on an invariant subspace. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure HodgeData (q : Pairing V) (D A : End ℝ V) : Prop where
  positive : Positive q ⊤
  adj : ∀ x y, q (D x) y = q x (A y)
  square : D * D = 0

namespace HodgeData
variable {q : Pairing V} {D A : End ℝ V} (h : HodgeData q D A)
include h

theorem swap (x y : V) : q x y = q y x := h.positive.sym x trivial y trivial

theorem adj' (x y : V) : q (A x) y = q x (D y) := by
  rw [h.swap,h.swap x,h.adj]

theorem selfAdjoint (x y : V) : q (lap D A x) y = q x (lap D A y) := by
  change q (D (A x) + A (D x)) y = q x (D (A y) + A (D y))
  rw [map_add,LinearMap.add_apply,map_add,h.adj,h.adj',h.adj',h.adj]

theorem energy (x : V) : q (lap D A x) x = q (A x) (A x) + q (D x) (D x) := by
  change q (D (A x) + A (D x)) x = _
  rw [map_add,LinearMap.add_apply,h.adj (A x) x,h.adj' (D x) x]

theorem zero_norm {x : V} (hx : q x x = 0) : x = 0 := by
  by_contra he
  exact (h.positive.pos x trivial he).ne' hx

theorem harmonic {x : V} : lap D A x = 0 ↔ D x = 0 ∧ A x = 0 := by
  constructor
  · intro hx
    have e := (h.energy x).symm
    rw [hx,map_zero,LinearMap.zero_apply] at e
    have h₁ := h.positive.nonneg (A x) trivial
    have h₂ := h.positive.nonneg (D x) trivial
    exact ⟨h.zero_norm (le_antisymm (e ▸ le_add_of_nonneg_left h₁) h₂),
      h.zero_norm (le_antisymm (e ▸ le_add_of_nonneg_right h₂) h₁)⟩
  rintro ⟨hd,ha⟩
  change D (A x) + A (D x) = 0
  rw [ha,hd,map_zero,map_zero,add_zero]

theorem bdry {x y : V} (hx : lap D A x = 0) (hy : D y = x) : x = 0 := by
  apply h.zero_norm
  calc
    q x x = q (D y) x := by rw [hy]
    _ = 0 := by rw [h.adj,(h.harmonic.mp hx).2,map_zero]

theorem comm : Commute D (lap D A) := by
  show D * (D*A+A*D) = (D*A+A*D) * D
  rw [mul_add,add_mul,← mul_assoc D D,h.square,zero_mul,mul_assoc A,h.square,
    mul_zero,zero_add,add_zero,mul_assoc]

variable [FiniteDimensional ℝ V]

theorem split (U : Submodule ℝ V) (inv : ∀ x ∈ U, lap D A x ∈ U)
    (x : V) (hx : x ∈ U) :
    ∃ z ∈ U, lap D A z = 0 ∧ ∃ y ∈ U, z + lap D A y = x := by
  let L : End ℝ U := (lap D A).restrict inv
  have dj : Disjoint (range L) (ker L) := by
    rw [Submodule.disjoint_def]
    rintro u ⟨v,rfl⟩ hu
    have he : lap D A (lap D A (v:V)) = 0 := congrArg Subtype.val (mem_ker.mp hu)
    apply Subtype.ext
    apply h.zero_norm
    change q (lap D A v) (lap D A v) = 0
    rw [h.selfAdjoint,he,map_zero]
  have span := Submodule.eq_top_of_disjoint _ _ L.finrank_range_add_finrank_ker.ge dj
  have mem : (⟨x,hx⟩ : U) ∈ range L ⊔ ker L := by rw [span]; exact trivial
  obtain ⟨_,⟨v,rfl⟩,z,hz,eq⟩ := Submodule.mem_sup.mp mem
  rw [add_comm] at eq
  exact ⟨z,z.2,congrArg Subtype.val (mem_ker.mp hz),v,v.2,congrArg Subtype.val eq⟩

omit [FiniteDimensional ℝ V] in
theorem exact_remainder {x z y : V} (cyc : D x = 0) (har : lap D A z = 0)
    (e : z + lap D A y = x) : z + D (A y) = x := by
  have hh : lap D A (D y) = 0 := by
    rw [← mul_apply_eq_comp,← h.comm.eq,mul_apply_eq_comp]
    have eq := congrArg D e
    rwa [map_add,(h.harmonic.mp har).1,zero_add,cyc] at eq
  change z + (D (A y) + A (D y)) = x at e
  rw [(h.harmonic.mp hh).2,add_zero] at e
  exact e

theorem representative (U : Submodule ℝ V) (inv : ∀ x ∈ U, lap D A x ∈ U)
    (x : V) (hx : x ∈ U) (cyc : D x = 0) :
    ∃ z ∈ U, lap D A z = 0 ∧ ∃ v, z + D v = x := by
  obtain ⟨z,hz,har,y,_,e⟩ := h.split U inv x hx
  exact ⟨z,hz,har,A y,h.exact_remainder cyc har e⟩

end HodgeData
end Nilsson.Wave
