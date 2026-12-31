module

public import Nilsson.ShaKummerDegree

/-! A Kummer representative in the actual quartic fixed field with
square norm, nontrivial modulo base scalars. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open IntermediateField Module
open scoped Classical

def Kummer.galois (k L : Type*) [Field k] [Field L] [Algebra k L] (hn : (-1 : L) ≠ 1) :
    Kummer Gal(L/k) L where
  R g := g.toRingEquiv
  mul := AlgEquiv.mul_apply
  inj _ _ he := AlgEquiv.ext fun t => DFunLike.congr_fun he t
  odd := hn

namespace Action
variable {E k L : Type*} [AddCommGroup E] [Module F E] [Fintype E]
  [Field k] [Field L] [Algebra k L] {M : Plane E}
  {A : Action Gal(L/k) M} {x y : Gal(L/k) → E} {γ : Gal(L/k) → F}
  {hn : (-1 : L) ≠ 1} {u : E → L} (hu : A.Lift x y γ (Kummer.galois k L hn) u)
  (ne : ∀ t, u t ≠ 0)

include hu

theorem Lift.fixed_sq (hx : A.Cocycle x) (a : E) :
    u a ^ 2 ∈ fixedField (A.stab x hx a) := by
  rw [mem_fixedField_iff]
  intro g hg
  exact (hu.square g a).trans (congrArg (fun t => u t ^ 2) (show A.roots x g a = a from hg))

theorem Lift.norm_sq [FiniteDimensional k L] [IsGalois k L] (hx : A.Cocycle x) (a : E)
    (trans : ∀ t, ∃ g, A.roots x g a = t) (α : fixedField (A.stab x hx a))
    (hα : (α : L) = u a ^ 2) :
    ∃ b : k, Algebra.norm k α = b ^ 2 := by
  choose s hs using trans
  obtain ⟨b,hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := k) (∏ t, u t)).mpr hu.product
  refine ⟨b,(algebraMap k L).injective ?_⟩
  rw [A.quartic_norm x hx a s hs,map_pow,hb,hα,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun t _ => (hu.square (s t) a).trans (by rw [hs])

include ne in
theorem Lift.no_scalar (hx : A.Cocycle x) (hy : A.Cocycle y) (hγ : A.Gamma x y γ)
    (fixed : ∀ z, (∀ g, A.ρ g z = z) → z = 0)
    (hi : LinearIndependent F ![A.cls x hx,A.cls y hy]) (a : E)
    (α : fixedField (A.stab x hx a)) (hα : (α : L) = u a ^ 2)
    (c : k) (z : fixedField (A.stab x hx a)) :
    α ≠ algebraMap k (fixedField (A.stab x hx a)) c * z ^ 2 := by
  intro he
  have he' : u a ^ 2 = algebraMap k L c * (z : L) ^ 2 := by rw [← hα,he]; rfl
  have eig (g : A.stab x hx a) : g.val (u a) =
      Kummer.sign L (A.transport x y γ g.val a) * u a := by
    have hg : A.roots x g.val a = a := g.property
    unfold transport
    rw [hg]
    exact hu.at_fixed g.val a hg
  obtain ⟨χ,hχ,hf⟩ := (Kummer.galois k L hn).extension (A.stab x hx a)
    (fun g => A.transport x y γ g.val a) (u a) (ne a) eig (algebraMap k L c) z
    (fun g => g.commutes c) (fun g => (mem_fixedField_iff _ _).mp z.property _ g.property) he'
  exact A.not_extended x y γ hx hy hγ fixed hi a χ hχ hf

end Action
end Nilsson.ShaBase
end
