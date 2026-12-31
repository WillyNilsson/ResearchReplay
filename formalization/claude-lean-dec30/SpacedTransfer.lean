import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# SpacedTransfer: the "restoring one pair" step as a tensor-coordinate identity

This file formalizes only the coordinate algebra of the "Restoring one pair"
paragraph of Section 8. It contains no geometry, Hodge theory or algebraicity.

* Tensors are finite index functions `X → K` over an arbitrary field `K`.
* `ι` indexes the background slots. `α` indexes a plane `U_a^+` and `β`
  indexes a plane `U_{a'}^-`.
* The starting tensor is `B ⊗ u ⊗ v`. Here `B` is the background tensor and
  `u`, `v` are the two reference lines with opposite superscripts.
* The pairing tensor `P ∈ U_a^+ ⊗ U_{a'}^-` is extended by four reference
  vectors `u₁ u₂ v₁ v₂`.
* We take the external product and permute it by an explicit index
  equivalence. The true pair goes to the target slots, and the displaced
  reference lines complete two reference triples.
* We contract against a two-triple linear functional `φ`. The result is
  `eval φ ⋯ • (B ⊗ P)`, and a nonzero rescaling recovers `B ⊗ P` exactly.
  A fixed permutation sign can be modelled as an extra nonzero scalar `ε`.
-/

open BigOperators

namespace SpacedTransfer

variable {K : Type*} [Field K] {ι α β : Type*} [Fintype α] [Fintype β]

/-- Starting tensor: background × reference line in `U_a^+` × reference line in `U_{a'}^-`. -/
def start (B : ι → K) (u : α → K) (v : β → K) : ι × α × β → K :=
  fun z => B z.1 * u z.2.1 * v z.2.2

/-- The pairing tensor `P`, extended by four reference vectors. -/
def pairingExt (P : α → β → K) (u₁ u₂ : α → K) (v₁ v₂ : β → K) :
    (α × β) × (α × α) × (β × β) → K :=
  fun z => P z.1.1 z.1.2 * u₁ z.2.1.1 * u₂ z.2.1.2 * v₁ z.2.2.1 * v₂ z.2.2.2

/-- External (tensor) product of coordinate tensors. -/
def extProd {X Y : Type*} (S : X → K) (Q : Y → K) : X × Y → K :=
  fun z => S z.1 * Q z.2

/-- Inverse direction of the slot permutation. -/
def permInv (ι α β : Type*) :
    (ι × (α × β)) × ((α × α × α) × (β × β × β)) →
      (ι × α × β) × ((α × β) × (α × α) × (β × β)) :=
  fun w => ((w.1.1, w.2.1.1, w.2.2.1),
            (w.1.2, (w.2.1.2.1, w.2.1.2.2), (w.2.2.2.1, w.2.2.2.2)))

/-- The slot permutation, as an explicit equivalence of index types.
It maps `((i,p,q),((p',q'),(a₁,a₂),(b₁,b₂)))` to
`((i,(p',q')),((p,a₁,a₂),(q,b₁,b₂)))`. -/
def perm (ι α β : Type*) :
    (ι × α × β) × ((α × β) × (α × α) × (β × β)) ≃
      (ι × (α × β)) × ((α × α × α) × (β × β × β)) where
  toFun z := ((z.1.1, z.2.1),
              ((z.1.2.1, z.2.2.1.1, z.2.2.1.2), (z.1.2.2, z.2.2.2.1, z.2.2.2.2)))
  invFun := permInv ι α β
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype α] [Fintype β] in
theorem perm_symm_apply (w : (ι × (α × β)) × ((α × α × α) × (β × β × β))) :
    (perm ι α β).symm w = permInv ι α β w := rfl

/-- Contraction of the two reference-triple slots against a two-triple functional `φ`. -/
def contract (φ : (α × α × α) → (β × β × β) → K)
    (T : (ι × (α × β)) × ((α × α × α) × (β × β × β)) → K) : ι × (α × β) → K :=
  fun x => ∑ s : α × α × α, ∑ t : β × β × β, φ s t * T (x, (s, t))

/-- Evaluation of `φ` on the two completed reference triples. -/
def eval (φ : (α × α × α) → (β × β × β) → K) (u u₁ u₂ : α → K) (v v₁ v₂ : β → K) : K :=
  ∑ s : α × α × α, ∑ t : β × β × β,
    φ s t * ((u s.1 * u₁ s.2.1 * u₂ s.2.2) * (v t.1 * v₁ t.2.1 * v₂ t.2.2))

/-- The full restoration operation: external product, permutation, then contraction. -/
def restore (φ : (α × α × α) → (β × β × β) → K) (B : ι → K) (u u₁ u₂ : α → K)
    (v v₁ v₂ : β → K) (P : α → β → K) : ι × (α × β) → K :=
  contract φ (fun w => extProd (start B u v) (pairingExt P u₁ u₂ v₁ v₂) ((perm ι α β).symm w))

/- Scope: the coordinate identity. The restoration operation gives the
evaluation of `φ` on the two reference triples, times the background tensor,
times the true pairing tensor. -/
theorem restore_eq (φ : (α × α × α) → (β × β × β) → K) (B : ι → K) (u u₁ u₂ : α → K)
    (v v₁ v₂ : β → K) (P : α → β → K) (i : ι) (p : α) (q : β) :
    restore φ B u u₁ u₂ v v₁ v₂ P (i, (p, q)) =
      eval φ u u₁ u₂ v v₁ v₂ * (B i * P p q) := by
  simp only [restore, contract, perm_symm_apply, permInv, extProd, start, pairingExt, eval,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/- Scope: nonzero rescaling. If the evaluation is nonzero, rescaling the
restored tensor recovers exactly background ⊗ pairing. -/
theorem restore_rescaled (φ : (α × α × α) → (β × β × β) → K) (B : ι → K)
    (u u₁ u₂ : α → K) (v v₁ v₂ : β → K) (P : α → β → K)
    (h : eval φ u u₁ u₂ v v₁ v₂ ≠ 0) (i : ι) (p : α) (q : β) :
    (eval φ u u₁ u₂ v v₁ v₂)⁻¹ * restore φ B u u₁ u₂ v v₁ v₂ P (i, (p, q)) =
      B i * P p q := by
  rw [restore_eq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/- Scope: version with a fixed nonzero permutation sign or scalar `ε`. -/
theorem restore_signed_rescaled (ε : K) (hε : ε ≠ 0)
    (φ : (α × α × α) → (β × β × β) → K) (B : ι → K)
    (u u₁ u₂ : α → K) (v v₁ v₂ : β → K) (P : α → β → K)
    (h : eval φ u u₁ u₂ v v₁ v₂ ≠ 0) (i : ι) (p : α) (q : β) :
    (ε * eval φ u u₁ u₂ v v₁ v₂)⁻¹ * (ε * restore φ B u u₁ u₂ v v₁ v₂ P (i, (p, q))) =
      B i * P p q := by
  rw [restore_eq, mul_inv]
  have key : ε⁻¹ * (eval φ u u₁ u₂ v v₁ v₂)⁻¹ *
      (ε * (eval φ u u₁ u₂ v v₁ v₂ * (B i * P p q))) =
      (ε⁻¹ * ε) * ((eval φ u u₁ u₂ v v₁ v₂)⁻¹ * eval φ u u₁ u₂ v v₁ v₂) *
        (B i * P p q) := by ring
  rw [key, inv_mul_cancel₀ hε, inv_mul_cancel₀ h, one_mul, one_mul]

end SpacedTransfer

#print axioms SpacedTransfer.restore_eq
#print axioms SpacedTransfer.restore_rescaled
#print axioms SpacedTransfer.restore_signed_rescaled
