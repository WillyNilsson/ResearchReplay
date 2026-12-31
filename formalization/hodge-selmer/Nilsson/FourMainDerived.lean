module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Abel

/-!
# The derived algebra of the enlarged product

Work in associative algebras of block endomorphisms. Restriction
to the original factor is an algebra homomorphism, while lifting
the original derived algebra is a Lie representation.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Submodule

variable {k R S : Type*} [Field k] [Ring R] [Ring S] [Algebra k R] [Algebra k S]

def derived (L : Submodule k R) :=
  span k {z | ∃ x ∈ L, ∃ y ∈ L, x * y - y * x = z}

theorem derived_map (p : R →ₐ[k] S) (L : Submodule k R) :
    (derived L).map p.toLinearMap = derived (L.map p.toLinearMap) := by
  unfold derived
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,by simp⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,y,hy,rfl⟩,by simp⟩

/-- Last assertion of Proposition realize. S is the original block,
R includes all the auxiliary blocks. The upper bound Z consists
of commuting scalar and central actions. D is the original derived
Lie algebra. -/
theorem diagonal (p : R →ₐ[k] S) (L Z : Submodule k R) (H D : Submodule k S)
    (diag : S →ₗ[k] R)
    (project : L.map p.toLinearMap = H) (original : derived H = D)
    (lie : ∀ x ∈ D, ∀ y ∈ D, x*y-y*x ∈ D)
    (hom : ∀ x ∈ D, ∀ y ∈ D, diag (x*y-y*x) = diag x * diag y - diag y * diag x)
    (left : ∀ x ∈ D, p (diag x) = x)
    (upper : L ≤ D.map diag ⊔ Z)
    (central : ∀ z ∈ Z, ∀ x ∈ D, z * diag x = diag x * z)
    (abelian : ∀ z ∈ Z, ∀ w ∈ Z, z*w = w*z) :
    derived L = D.map diag := by
  have hh : derived L ≤ D.map diag := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨_,⟨a,ha,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp (upper hx)
    obtain ⟨_,⟨b,hb,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp (upper hy)
    refine ⟨_,lie _ ha _ hb,?_⟩
    rw [hom _ ha _ hb,add_mul,add_mul,mul_add,mul_add,mul_add,mul_add,
      central z hz b hb, central w hw a ha,abelian z hz w hw]
    abel
  apply le_antisymm hh
  have he : (derived L).map p.toLinearMap = D := by rw [derived_map,project,original]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨v,hv,hev⟩ := (show x ∈ (derived L).map p.toLinearMap from he.symm ▸ hx)
  obtain ⟨y,hy,rfl⟩ := hh hv
  change p (diag y) = x at hev
  rw [left _ hy] at hev
  rwa [← hev]

end Nilsson.FourMain

#print axioms Nilsson.FourMain.derived_map
#print axioms Nilsson.FourMain.diagonal
