module

public import Nilsson.KugaCMRecover

/-! The two CM factors are dual and the second action is inverse
transpose to the first. The perfect pairing is proved from the adjoint
idempotents and nondegeneracy on the full quadratic space. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
variable (p q : End K T) (g : T ≃ₗ[K] T)

def blockPair : range q →ₗ[K] Dual K (range p) :=
  ((Q.polarBilin.comp (range q).subtype).compl₂ (range p).subtype)

omit [FiniteDimensional K T] [CharZero K] in
theorem in_range (e : ∀ t, p (p t) = p t) (x : range p) : p x = x := by
  obtain ⟨x,⟨t,rfl⟩⟩ := x
  exact e t

include hn in
omit [FiniteDimensional K T] [CharZero K] in
theorem block_inj (e : Paired Q p q) : Function.Injective (blockPair Q p q) := by
  intro x y he
  apply Subtype.ext
  apply hn
  ext t
  have hh : Q.polarBilin x (p t) = Q.polarBilin y (p t) :=
    LinearMap.congr_fun he ⟨p t,⟨t,rfl⟩⟩
  have h := Paired.flip Q p q e
  rwa [← h.adj,← h.adj,in_range q e.qq x,in_range q e.qq y] at hh

def blockDual (e : Paired Q p q) : range q ≃ₗ[K] Dual K (range p) :=
  LinearEquiv.ofInjectiveOfFinrankEq (blockPair Q p q) (block_inj Q hn p q e) (by
    have le := LinearMap.finrank_le_finrank_of_injective (block_inj Q hn p q e)
    have ge := LinearMap.finrank_le_finrank_of_injective
      (block_inj Q hn q p (Paired.flip Q p q e))
    rw [Subspace.dual_finrank_eq] at le ge ⊢
    exact le_antisymm le ge)

def blockAction (e : ∀ t, p (p t) = p t) (h : Stable p g) : range p ≃ₗ[K] range p :=
  let f : range p →ₗ[K] range p := g.toLinearMap.restrict (by
    intro x hx
    exact ⟨g x,h x (in_range p e ⟨x,hx⟩)⟩)
  LinearEquiv.ofInjectiveEndo f (by
    intro x y he
    exact Subtype.ext (g.injective (congrArg Subtype.val he)))

omit [CharZero K] in
theorem inverse_transpose (e : Paired Q p q) (hg : ∀ t, Q (g t) = Q t)
    (hp : Stable p g) (hq : Stable q g) (x : range q) :
    blockDual Q hn p q e (blockAction q g e.qq hq x) =
      (blockAction p g e.pp hp).symm.dualMap (blockDual Q hn p q e x) := by
  ext y
  obtain ⟨z,rfl⟩ := (blockAction p g e.pp hp).surjective y
  rw [LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply]
  exact polar_map Q g hg x z

end Nilsson.Kuga
