module

public import Nilsson.ShaAffineMain
import Mathlib.Tactic.Abel

/-! Compatibility with a general coefficient group for the global
correcting cochain and actual four-torsion cocycles at each place. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase

variable {E Γ C L : Type*} [AddCommGroup E] [Module F E] [Fintype E] [Group Γ]
  [AddCommGroup C] [AddCommGroup L] {M : Plane E} {A : Action Γ M}

section Global
variable [DistribMulAction Γ C] (ι : F →+ C)

def differential₂ (β : Γ → Γ → C) (g h k : Γ) :=
  g • β h k - β (g*h) k + β g (h*k) - β g h

theorem correct_twist (fixed : ∀ g : Γ, ∀ b : F, g • ι b = ι b)
    (x y : Γ → E) (γ χ : Γ → F) (o : Γ → Γ → E) (β : Γ → Γ → C)
    (hγ : A.Gamma x y γ) (hχ : Character χ)
    (hβ : ∀ g h k, differential₂ β g h k = ι (M.e (o g h) (A.ρ (g*h) (y k))))
    (g h k : Γ) :
    differential₂ (fun g h => β g h + ι (χ g * γ h)) g h k =
      ι (M.e (o g h + χ g • A.ρ g (x h)) (A.ρ (g*h) (y k))) := by
  have he := A.global_correction x y γ χ 0 0 hγ hχ
    (by intro a b c; simp [derivative]) g h k
  simp only [Pi.zero_apply,zero_add] at he
  rw [map_add,LinearMap.add_apply,map_add,← hβ,← he]
  simp only [differential₂,derivative,smul_add,fixed,map_add,map_sub]
  abel

end Global

namespace Four
variable (T : Four A L) (exact₂ : ∀ t, T.proj t = 0 → ∃ z, T.incl z = t)

include exact₂

theorem difference (x : Γ → E) (f f' : Γ → L)
    (hf : ∀ g, T.proj (f g) = x g) (hf' : ∀ g, T.proj (f' g) = x g) :
    ∃ z : Γ → E, ∀ g, f' g = f g + T.incl (z g) := by
  have he (g : Γ) : ∃ t, T.incl t = f' g - f g :=
    exact₂ _ (by rw [map_sub,hf,hf',sub_self])
  choose z hz using he
  exact ⟨z,fun g => by rw [hz,add_sub_cancel]⟩

theorem compatible {P : Type*} (x : Γ → E)
    (χ : (P → F) → Γ → F) (globalLift : Γ → L) (f : (P → F) → Γ → L)
    (hg : ∀ g, T.proj (globalLift g) = x g)
    (hf : ∀ u g, T.proj (f u g) = x g)
    (h : ∀ g k, T.differential (f 0) g k = 0)
    (h' : ∀ u g k, T.twistedDiff (χ u) (f u) g k = 0) :
    ∃ (r : Γ → E) (z : (P → F) → Γ → E),
      (∀ g, f 0 g = globalLift g + T.incl (r g)) ∧
      (∀ u g, f u g = globalLift g + T.incl (r g + z u g)) ∧
      (∀ u, A.LocalLift x (z u) (χ u)) := by
  obtain ⟨r,hr⟩ := T.difference exact₂ x globalLift (f 0) hg (hf 0)
  choose z hz using fun u => T.difference exact₂ x (f 0) (f u) (hf 0) (hf u)
  exact ⟨r,z,hr,fun u g => by rw [hz,hr,map_add,add_assoc],
    fun u => T.local_lift x (z u) (χ u) (f 0) (f u) (hf u) (hz u) h (h' u)⟩

end Four
end Nilsson.ShaBase
end
