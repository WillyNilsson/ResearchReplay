module

public import Nilsson.FourMainForms
public import Mathlib.Tactic.Abel

/-!
# Constructing the half-spin quartic from Clifford multiplication

All Lie actions are indexed by the same set J. The invariant
trilinear pairing corresponds to the Clifford operator
V ⊗ S → S*. The vector module V need not be an allowed column.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.Clifford

open Module

variable {K V S J : Type*} [Field K] [AddCommGroup V] [AddCommGroup S]
    [Module K V] [Module K S]

abbrev Operator (K V S : Type*) [Field K] [AddCommGroup V] [AddCommGroup S]
    [Module K V] [Module K S] := V →ₗ[K] S →ₗ[K] S →ₗ[K] K

/-- Transpose the vector argument to the target. -/
def transpose (L : Operator K V S) : S →ₗ[K] S →ₗ[K] Module.Dual K V where
  toFun a := (L.flip a).flip
  map_add' a b := by ext c v; simp
  map_smul' t a := by ext c v; simp

def dual (τ : J → Module.End K V) (x : J) : Module.End K (Module.Dual K V) :=
  -(τ x).dualMap

variable (L : Operator K V S) (ρ : J → Module.End K S) (τ : J → Module.End K V)

def Equivariant := ∀ x v a b, L v (ρ x a) b + L v a (ρ x b) = -L (τ x v) a b

theorem intertwines (h : Equivariant L ρ τ) (x : J) (a b : S) :
    dual τ x (transpose L a b) = transpose L (ρ x a) b + transpose L a (ρ x b) := by
  ext1 v
  exact (h x v a b).symm

/-- Nonzero Clifford multiplication suffices for surjectivity on
the irreducible dual vector module. -/
theorem onto (h : Equivariant L ρ τ) (hn : ∃ v a b, L v a b ≠ 0)
    (simple : ∀ W : Submodule K (Module.Dual K V),
      (∀ x u, u ∈ W → dual τ x u ∈ W) → W = ⊥ ∨ W = ⊤) :
    Submodule.span K (Set.range fun v : S × S => transpose L v.1 v.2) = ⊤ := by
  let W := Submodule.span K (Set.range fun v : S × S => transpose L v.1 v.2)
  have he (a b : S) : transpose L a b ∈ W :=
    Submodule.subset_span ⟨(a,b),rfl⟩
  have stable (x : J) (u : Module.Dual K V) (hu : u ∈ W) : dual τ x u ∈ W := by
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨a,b⟩,rfl⟩ := hy
      rw [intertwines L ρ τ h]
      exact W.add_mem (he _ _) (he _ _)
    | zero => rw [map_zero]; exact W.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
    | smul a b _ hb => rw [map_smul]; exact W.smul_mem a hb
  refine (simple W stable).resolve_left ?_
  intro hw
  obtain ⟨v,a,b,hv⟩ := hn
  have heq : transpose L a b = 0 := by simpa [hw] using he a b
  exact hv (LinearMap.congr_fun heq v)

def tensor (L : Operator K V S) (q : Module.Dual K V →ₗ[K] Module.Dual K V →ₗ[K] K)
    (a b c d : S) := q (transpose L a b) (transpose L c d)

theorem quartic (h : Equivariant L ρ τ) (hn : ∃ v a b, L v a b ≠ 0)
    (simple : ∀ W : Submodule K (Module.Dual K V),
      (∀ x u, u ∈ W → dual τ x u ∈ W) → W = ⊥ ∨ W = ⊤)
    (q : Module.Dual K V →ₗ[K] Module.Dual K V →ₗ[K] K)
    (hq : ∃ x y, q x y ≠ 0) (inv : ∀ x u v, q (dual τ x u) v + q u (dual τ x v) = 0) :
    (∃ a b c d, tensor L q a b c d ≠ 0) ∧
    ∀ x a b c d, tensor L q (ρ x a) b c d + tensor L q a (ρ x b) c d +
      tensor L q a b (ρ x c) d + tensor L q a b c (ρ x d) = 0 := by
  refine ⟨Column.quartic _ (onto L ρ τ h hn simple) q hq,?_⟩
  intro x a b c d
  have he := inv x (transpose L a b) (transpose L c d)
  rw [intertwines L ρ τ h,intertwines L ρ τ h,map_add q,LinearMap.add_apply,map_add] at he
  unfold tensor
  rwa [add_assoc (_ + _)]

end Nilsson.FourMain.Clifford

#print axioms Nilsson.FourMain.Clifford.onto
#print axioms Nilsson.FourMain.Clifford.quartic
