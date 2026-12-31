module

public import Nilsson.EffectiveCost
public import Mathlib.LinearAlgebra.Projection

/-!
# Effectivity of the central Hom space in Proposition ef

The argument takes place after extension of scalars. Only the derived
types that actually contribute to the target need have the two
extreme lines. Minimality supplies precisely these lines.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

variable {K P U S I : Type*} [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup U] [Module K U]

def Stable (ρ : S → P →ₗ[K] P) (B : Submodule K P) : Prop :=
  ∀ s, ∀ v ∈ B, ρ s v ∈ B

def Simple (ρ : S → P →ₗ[K] P) (B : Submodule K P) : Prop :=
  Stable ρ B ∧ ∀ A ≤ B, Stable ρ A → A = ⊥ ∨ A = B

variable {ρ : S → P →ₗ[K] P} {σ : S → U →ₗ[K] U} {f : P →ₗ[K] U}

theorem Equivariant.ker (h : Equivariant ρ σ f) : Stable ρ (LinearMap.ker f) := by
  intro s v hv
  change f (ρ s v) = 0
  have he : f (ρ s v) = σ s (f v) := LinearMap.congr_fun (h s) v
  rw [he,LinearMap.mem_ker.mp hv,map_zero]

theorem Equivariant.range (h : Equivariant ρ σ f) : Stable σ (LinearMap.range f) := by
  rintro s _ ⟨v,rfl⟩
  exact ⟨ρ s v,LinearMap.congr_fun (h s) v⟩

theorem Equivariant.surjective (h : Equivariant ρ σ f) (hn : f ≠ 0)
    (hu : Simple σ ⊤) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  exact (hu.2 _ le_top h.range).resolve_left (fun e => hn (LinearMap.range_eq_bot.mp e))

theorem Simple.faithful {B : Submodule K P} (hb : Simple ρ B) (hf : Equivariant ρ σ f)
    (hn : ¬ B ≤ LinearMap.ker f) {v : P} (hv : v ∈ B) (hz : v ≠ 0) : f v ≠ 0 := by
  have h : Stable ρ (B ⊓ LinearMap.ker f) :=
    fun s u hu => ⟨hb.1 s u hu.1,hf.ker s u hu.2⟩
  have he := (hb.2 _ inf_le_left h).resolve_right (fun e => hn (inf_eq_left.mp e))
  intro e
  have hh : v ∈ B ⊓ LinearMap.ker f := ⟨hv,LinearMap.mem_ker.mpr e⟩
  rw [he,Submodule.mem_bot] at hh
  exact hz hh

abbrev Grading (K E : Type*) [Field K] [AddCommGroup E] [Module K E] :=
  ℤ → ℤ → Submodule K E

def IsEffective (A : Grading K U) : Prop :=
  ∀ p q, ∀ v ∈ A p q, v ≠ 0 → 0 ≤ p ∧ 0 ≤ q

def Homogeneous (A : Grading K P) (B : Grading K U)
    (f : P →ₗ[K] U) (a b : ℤ) : Prop :=
  ∀ p q, ∀ v ∈ A p q, f v ∈ B (a+p) (b+q)

/-- The input about the two extreme lines is conditional on a nonzero
restriction to the given summand. -/
theorem effective_hom (A : Grading K P) (B : Grading K U)
    (effective : IsEffective B) (d : ℕ) (parts : I → Submodule K P)
    (decomp : (⨆ i, parts i) = ⊤) (simple : ∀ i, Simple ρ (parts i))
    (hf : Equivariant ρ σ f) (hn : f ≠ 0)
    (extremes : ∀ i, ¬ parts i ≤ LinearMap.ker f →
      (∃ x ∈ parts i, x ∈ A d 0 ∧ x ≠ 0) ∧ (∃ y ∈ parts i, y ∈ A 0 d ∧ y ≠ 0))
    {a b : ℤ} (type : Homogeneous A B f a b) : 0 ≤ a ∧ 0 ≤ b := by
  have hs : ∃ i, ¬ parts i ≤ LinearMap.ker f := by
    by_contra! h
    have hh := iSup_le h
    rw [decomp,top_le_iff] at hh
    exact hn (LinearMap.ker_eq_top.mp hh)
  obtain ⟨i,hi⟩ := hs
  obtain ⟨⟨x,hx,hx',hxz⟩,⟨y,hy,hy',hyz⟩⟩ := extremes i hi
  have hx'' := effective _ _ _ (type _ _ x hx') ((simple i).faithful hf hi hx hxz)
  have hy'' := effective _ _ _ (type _ _ y hy') ((simple i).faithful hf hi hy hyz)
  simpa only [add_zero] using And.intro hy''.1 hx''.2

end Nilsson.Effective

#print axioms Nilsson.Effective.Equivariant.surjective
#print axioms Nilsson.Effective.effective_hom
