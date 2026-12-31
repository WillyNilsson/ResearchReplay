module

public import Nilsson.Blocks
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel

/-! The four-corner comparison for lem:ramsey, including its changing control subspaces. -/
@[expose] public section
noncomputable section
namespace Nilsson.Obstruction
open Matrix Module LinearMap

section Rank
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [FiniteDimensional K V] 

abbrev Form (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := V →ₗ[K] V →ₗ[K] K

def cut (G : Form K V) (S : Submodule K V) : Form K S := G.compl₁₂ S.subtype S.subtype

def rk (G : Form K V) : ℕ := finrank K (range G)

theorem sub_rank (G H : Form K V) : rk (G - H) ≤ rk G + rk H := by
  have he : range (G-H) ≤ range G ⊔ range H := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (range G) (range H)
  unfold rk
  exact (Submodule.finrank_mono he).trans (by omega)

theorem pull_rank (G : Form K V) (f : W →ₗ[K] V) :
    rk (G.compl₁₂ f f) ≤ rk G := by
  have he : range (G.compl₁₂ f f) ≤ (range G).map f.dualMap := by
    rintro _ ⟨w, rfl⟩
    exact ⟨G (f w), ⟨f w, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono he).trans (Submodule.finrank_map_le _ _)

theorem common_rank (G : Form K V) (S : Submodule K V) (f : W →ₗ[K] V)
    (h : ∀ w, f w ∈ S) : rk (G.compl₁₂ f f) ≤ rk (cut G S) :=
  pull_rank (cut G S) (f.codRestrict S h)

end Rank

variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Hypotheses after choosing the affine box and a homogeneous subblock.
The fixed and single-variable terms are arbitrary. -/
structure Grid (T : Big I →ₗ[F] Big I →ₗ[F] Big I)
    (S : Long I → Long I → Form F V) (K : Long I → Long I → Submodule F V) where
  embed : Big I →ₗ[F] V
  admissible : ∀ x y, ∀ A ∈ controls x y, embed A ∈ K x y
  row : Long I → Form F (Big I)
  col : Long I → Form F (Big I)
  expand : ∀ x y A B, S x y (embed A) (embed B) =
    x ⬝ᵥ (T A B *ᵥ y) + row x A B + col y A B

variable {T : Big I →ₗ[F] Big I →ₗ[F] Big I}
  {S : Long I → Long I → Form F V} {K : Long I → Long I → Submodule F V}
  (G : Grid T S K)

def project (x y : Long I) := G.embed.comp (controls x y).subtype

omit [FiniteDimensional F V] [DecidableEq I] in
theorem four (x y : Long I) :
    let f := project G x y
    restricted T x y =
      ((S x y).compl₁₂ f f - (S 0 y).compl₁₂ f f) -
      ((S x 0).compl₁₂ f f - (S 0 0).compl₁₂ f f) := by
  dsimp only
  apply LinearMap.ext
  intro A
  apply LinearMap.ext
  intro B
  change x ⬝ᵥ (T A B *ᵥ y) =
    (S x y (G.embed A) (G.embed B) - S 0 y (G.embed A) (G.embed B)) -
    (S x 0 (G.embed A) (G.embed B) - S 0 0 (G.embed A) (G.embed B))
  simp only [G.expand, zero_dotProduct, mulVec_zero, dotProduct_zero]
  abel

include G in
omit [DecidableEq I] in
theorem four_bound (x y : Long I) :
    rk (restricted T x y) ≤ rk (cut (S x y) (K x y)) + rk (cut (S 0 y) (K 0 y)) +
      (rk (cut (S x 0) (K x 0)) + rk (cut (S 0 0) (K 0 0))) := by
  rw [four G]
  refine (sub_rank _ _).trans (Nat.add_le_add
    ((sub_rank _ _).trans (Nat.add_le_add (common_rank _ _ _ ?_) (common_rank _ _ _ ?_)))
    ((sub_rank _ _).trans (Nat.add_le_add (common_rank _ _ _ ?_) (common_rank _ _ _ ?_))))
  · exact fun a => G.admissible x y _ a.property
  · exact fun a => G.admissible 0 y a ⟨zero_vecMul _, a.property.2⟩
  · exact fun a => G.admissible x 0 a ⟨a.property.1, mulVec_zero _⟩
  · exact fun a => G.admissible 0 0 a ⟨zero_vecMul _, mulVec_zero _⟩

include G in
theorem high_corner (hs : ∀ A B, T A B = T B A) (hd : ∀ A, T A A = A)
    (ht : Stable T) (r : ℕ) (hr : 4*r < Fintype.card I) :
    ∃ x y, r < rk (cut (S x y) (K x y)) := by
  obtain ⟨x, y, hxy⟩ := block_rank T ht hs hd
  have he := hxy.trans (four_bound G x y)
  by_contra! h
  have h₁ := h x y
  have h₂ := h 0 y
  have h₃ := h x 0
  have h₄ := h 0 0
  omega

end Nilsson.Obstruction
