module

public import Nilsson.EffectiveSummand

/-!
# The conjugation action on the central Hom space

The normality assumption uses the same conjugate in the source
and target. It makes the Hom space stable under conjugation by G.
Its derived action is then trivial by the intertwiner identity.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

variable {K P U S G : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup U] [Module K U]

def homSpace (ρ : S → P →ₗ[K] P) (σ : S → U →ₗ[K] U) : Submodule K (P →ₗ[K] U) where
  carrier := {f | Equivariant ρ σ f}
  zero_mem' := by intro s; simp
  add_mem' := by
    intro f g hf hg s
    exact (LinearMap.add_comp _ _ _).trans ((congrArg₂ (·+·) (hf s) (hg s)).trans
      (LinearMap.comp_add _ _ _).symm)
  smul_mem' := by
    intro a f hf s
    apply LinearMap.ext
    intro x
    have e : f (ρ s x) = σ s (f x) := LinearMap.congr_fun (hf s) x
    simp [e]

structure Normal (ρ : G → P ≃ₗ[K] P) (σ : G → U ≃ₗ[K] U) (ι : S → G) : Prop where
  conjugate : ∀ g s, ∃ t,
    (∀ x, ρ (ι s) (ρ g x) = ρ g (ρ (ι t) x)) ∧
    (∀ y, σ (ι s) (σ g y) = σ g (σ (ι t) y))

abbrev action (ρ : G → P ≃ₗ[K] P) := fun g => (ρ g).toLinearMap

abbrev central (ρ : G → P ≃ₗ[K] P) (σ : G → U ≃ₗ[K] U) (ι : S → G) :=
  homSpace (action ρ ∘ ι) (action σ ∘ ι)

namespace Normal

variable {ρ : G → P ≃ₗ[K] P} {σ : G → U ≃ₗ[K] U} {ι : S → G} (N : Normal ρ σ ι)

theorem interchange (f : central ρ σ ι) (s : S) (x : P) :
    f.val (ρ (ι s) x) = σ (ι s) (f.val x) := LinearMap.congr_fun (f.property s) x

include N in
theorem stable (g : G) (f : central ρ σ ι) :
    (σ g).toLinearMap.comp (f.val.comp (ρ g).symm.toLinearMap) ∈ central ρ σ ι := by
  intro s
  obtain ⟨t,hp,hu⟩ := N.conjugate g s
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (ρ g).surjective x
  change σ g (f.val ((ρ g).symm (ρ (ι s) (ρ g v)))) =
    σ (ι s) (σ g (f.val ((ρ g).symm (ρ g v))))
  rw [hp,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,interchange,hu]

def conjugation (g : G) : central ρ σ ι →ₗ[K] central ρ σ ι where
  toFun := fun f => ⟨_,N.stable g f⟩
  map_add' := by
    intro f k
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change σ g (f.val _ + k.val _) = σ g (f.val _) + σ g (k.val _)
    rw [map_add]
  map_smul' := by
    intro a f
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change σ g (a • f.val _) = a • σ g (f.val _)
    rw [map_smul]

theorem evaluate (g : G) (f : central ρ σ ι) (x : P) :
    (N.conjugation g f).val (ρ g x) = σ g (f.val x) := by
  change σ g (f.val ((ρ g).symm (ρ g x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem trivial (s : S) : N.conjugation (ι s) = LinearMap.id := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (ρ (ι s)).surjective x
  exact (N.evaluate (ι s) f v).trans (interchange f s v).symm

end Normal
end Nilsson.Effective

#print axioms Nilsson.Effective.Normal.stable
#print axioms Nilsson.Effective.Normal.trivial
