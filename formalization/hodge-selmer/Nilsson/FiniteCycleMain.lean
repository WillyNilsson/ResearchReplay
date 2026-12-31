module

public import Nilsson.FiniteCycleNormal

/-! # Growth with the Lie dimension derived from the two-summand action -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module Filter
open scoped Topology

/-- U is the full Lie algebra and π its projection to the complement.
Faithfulness identifies the kernel with an operator space L on E.
The integers h,q are the dimensions of U and the projected image. -/
structure LieModel (r v s h q : ℕ) where
  K : Type
  E : Type
  U : Type
  W : Type
  [field : Field K]
  [char : CharZero K]
  [group : AddCommGroup E]
  [mod : Module K E]
  [finite : FiniteDimensional K E]
  [groupU : AddCommGroup U]
  [modU : Module K U]
  [finiteU : FiniteDimensional K U]
  [groupW : AddCommGroup W]
  [modW : Module K W]
  P : Pairing K E
  parity : P.ε = (-1:K)^r
  nondeg : Function.Injective P.B
  V : Submodule K E
  H : Subgroup (E ≃ₗ[K] E)
  G : Subgroup (E ≃ₗ[K] E)
  L : Submodule K (End K E)
  classical : ClassicalData P V G H L
  skew : ∀ T ∈ L, P.Skew T
  π : U →ₗ[K] W
  faithful : π.ker ≃ₗ[K] L
  moving : finrank K V = v
  total : finrank K E = v+s
  lie : finrank K U = h
  image : finrank K π.range = q

theorem LieModel.answer {r v s h q : ℕ} (A : LieModel r v s h q) (large : s < v) :
    (h:ℝ) = g r ((v:ℝ)+s)+q := by
  let := A.field
  let := A.char
  let := A.group
  let := A.mod
  let := A.finite
  let := A.groupU
  let := A.modU
  let := A.finiteU
  let := A.groupW
  let := A.modW
  have he := A.classical.last (by rw [A.moving,A.total]; omega) A.nondeg A.skew
    r A.parity A.π A.faithful
  rw [A.lie,A.image,A.total,Nat.cast_add] at he
  exact he

/-- Combined Theorem growth, starting with the local compact models
and the classical group action on the moving summand. -/
theorem growth {X : Type*} (F : Family X) (b : X → ℕ → ℕ) (c : X → ℕ → ℕ → ℕ)
    (h q : X → ℕ → ℕ) (bQ : X → ℕ) (cQ : X → ℕ → ℕ)
    (bound : ∀ x, F.s x ≤ F.u x)
    (full : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d → Model (b x d) (c x d) (h x d))
    (part : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d →
      (bQ x = 0 ∧ q x d = 0) ∨ Model (bQ x) (cQ x) (q x d))
    (groups : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d →
      Nonempty (LieModel (F.dim x-1) (F.v x d) (F.s x) (h x d) (q x d)))
    (defect : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d → (F.B x ↔ F.s x = 0))
    (x : X) (hx : 2 ≤ F.dim x) :
    ∃ C : ℕ, ∀ d, F.Admissible x d →
      (F.B x ↔ F.s x = 0) ∧
      Exponent (b x d) (c x d) (g (F.dim x-1) ((F.v x d:ℝ)+F.s x) + C) ∧
      ∃ k : ℝ, 0 < k ∧ Tendsto (ratio (b x d) (c x d)
        (g (F.dim x-1) ((F.v x d:ℝ)+F.s x) + C)) atTop (𝓝 k) := by
  let data : Geometry F := {
    b := b, c := c, h := h, q := q, bQ := bQ, cQ := cQ
    full := full, part := part, defect := defect
    last := by
      intro y hy d hd
      obtain ⟨A⟩ := groups y hy d hd
      apply A.answer
      have ht := hd.1.2
      have hb := bound y
      omega }
  exact data.growth x hx

end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.LieModel.answer
#print axioms Nilsson.FiniteCycle.growth
