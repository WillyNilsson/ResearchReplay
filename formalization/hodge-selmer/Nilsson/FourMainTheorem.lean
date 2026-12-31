module

public import Nilsson.FourMainReduction
public import Nilsson.FourSharpDescent

/-!
# The rational conclusion from a finite stabilizer reduction

The Tannakian input is pointwise invariants = generated subspace
after extending coefficients. The rest of the reduction and the
descent of containment are internal.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open scoped TensorProduct

universe u

variable {G K I R L : Type*} [Group G] [Field K] [Group L]
  {T : Column.{_,_,u} G K} {C : CM G K I} {A : R → Ideal T}
  {B : R → Set (Column.{_,_,u} G K)} {q : G →* L}

/-- A spanning decomposition of the original representation over K.
The ambient group L acts faithfully on this representation. -/
structure Original (C : CM G K I) (B : R → Set (Column.{_,_,u} G K)) (q : G →* L) where
  V : Type*
  [add : AddCommGroup V]
  [mod : Module K V]
  act : L →* V ≃ₗ[K] V
  faithful : Function.Injective act
  J : Type*
  X : J → Column.{_,_,u} G K
  built : ∀ j, Column.Build C (⋃ i, B i) (X j)
  e : ∀ j, (X j).V →ₗ[K] V
  intertwine : ∀ g j x, act (q g) (e j x) = e j ((X j).act g x)
  span : Submodule.span K (Set.range fun v : Σ j, (X j).V => e v.1 v.2) = ⊤

attribute [instance] Original.add Original.mod

theorem Original.detect (O : Original C B q) (g : G) (hg : ∀ X ∈ Set.range O.X, X.Fix g) :
    q g = 1 := by
  apply O.faithful
  rw [map_one]
  have he : (O.act (q g)).toLinearMap = LinearMap.id := by
    apply LinearMap.ext_on_range O.span
    rintro ⟨j,x⟩
    change O.act (q g) (O.e j x) = O.e j x
    rw [O.intertwine,hg _ ⟨j,rfl⟩]
  exact LinearEquiv.ext (fun v => LinearMap.congr_fun he v)

variable [Fintype R] [Fintype I] [Nonempty I] [IsAlgClosed K]

theorem Original.restrict {N : Subgroup G} (D : Reduction C N A B)
    (O : Original C B q) (H : Subgroup L) (hq : ∀ h ∈ N, q h ∈ H) (g : G) :
    q g ∈ H :=
  D.restrict q H hq (Set.range O.X) (Set.forall_mem_range.mpr O.built) O.detect g

/-- Theorem main, conditional on the structural and tensor-category
inputs. The whole fixed auxiliary list occurs in D and O, independent
of the tensor space M. A target family D₀ need only be fixed by H. -/
theorem main {k M : Type*} [Field k] [Algebra k K] [AddCommGroup M] [Module k M]
    (D : Reduction C C.H A B) (O : Original C B q) (H : Subgroup L)
    (hq : ∀ h ∈ C.H, q h ∈ H)
    (ρ : L →* (K ⊗[k] M) ≃ₗ[K] (K ⊗[k] M))
    (D₀ generated : Submodule k M)
    (hodge : ∀ h ∈ H, ∀ t ∈ D₀.baseChange K, ρ h t = t)
    (duality : ∀ t, (∀ g : G, ρ (q g) t = t) → t ∈ generated.baseChange K) :
    D₀ ≤ generated := by
  apply FourSharp.Standard.descend_submodule K
  intro t ht
  apply duality
  intro g
  exact hodge _ (O.restrict D H hq g) t ht

end Nilsson.FourMain

#print axioms Nilsson.FourMain.Original.detect
#print axioms Nilsson.FourMain.Original.restrict
#print axioms Nilsson.FourMain.main
