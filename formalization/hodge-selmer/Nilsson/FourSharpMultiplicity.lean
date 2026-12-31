module

public import Nilsson.FourSharpBounds
public import Nilsson.FourSharpScalar

/-!
# Large factors, overlap of supports and the determinant-cost alternatives

A constituent contributes its dimension once to the total budget.
A nontrivial standard module and its dual contribute equal total
multiplicity. Two different ideals acting on the same constituent
cost at least the product of their representation dimensions.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Finset
open scoped Classical

variable {I C : Type*} [Fintype C]

structure Constituents (I C : Type*) [Fintype C] (g : ℕ) where
  dim : C → ℕ
  degree : I → ℕ
  support : I → Finset C
  copies : I → ℕ
  positive : ∀ i, 1 ≤ copies i
  size : ∀ i, 4 ≤ degree i
  total : ∑ c, dim c = 2*g
  paired : ∀ i, ∑ c ∈ support i, dim c = 2 * degree i * copies i
  product : ∀ i j, i ≠ j → ∀ c ∈ support i, c ∈ support j →
    degree i * degree j ≤ dim c

namespace Constituents

variable {g : ℕ} (A : Constituents I C g)

theorem budget (i : I) : 2 * A.degree i * A.copies i ≤ 2*g := by
  rw [← A.paired,← A.total]
  exact sum_le_sum_of_subset (subset_univ _)

theorem degree_le (i : I) : A.degree i ≤ g := by
  have hh := Nat.mul_le_mul_left (2*A.degree i) (A.positive i)
  have he := A.budget i
  omega

theorem single (i : I) (large : g < 2 * A.degree i) : A.copies i = 1 := by
  have hp := A.positive i
  by_contra hn
  have hh := Nat.mul_le_mul_left (2*A.degree i) (show 2 ≤ A.copies i by omega)
  have he := A.budget i
  omega

theorem unique (i j : I) (hi : g < 2*A.degree i) (hj : g < 2*A.degree j) : i = j := by
  by_contra hn
  by_cases he : Disjoint (A.support i) (A.support j)
  · have hh : ∑ c ∈ A.support i ∪ A.support j, A.dim c ≤ ∑ c, A.dim c :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_union he,A.paired,A.paired,A.single i hi,A.single j hj,A.total] at hh
    omega
  obtain ⟨c,hc,hc'⟩ := not_disjoint_iff.mp he
  have h₁ := Nat.mul_le_mul_left (A.degree i) (A.size j)
  have h₂ := A.product _ _ hn c hc hc'
  have h₃ : A.dim c ≤ 2*g := A.total ▸ single_le_sum (f:=A.dim) (fun _ _ => Nat.zero_le _)
    (mem_univ c)
  omega

theorem fixed (i : I) (hi : g < 2*A.degree i)
    (σ : Equiv.Perm I) (invariant : ∀ j, A.degree (σ j) = A.degree j) : σ i = i :=
  A.unique _ _ (by rw [invariant]; exact hi) hi

/-- An eligible reciprocal test cannot have full size and
unbalanced signature. In the full-size case, L is the ambient
reciprocal group on one standard summand and H its Hodge subgroup. -/
theorem linear {K L : Type*} [Field K] [IsAlgClosed K] [Group L]
    (i : I) {p q : ℕ} (hq : 2 ≤ q) (hp : q ≤ p) (dim : A.degree i = p+q)
    (det : L →* Kˣ) (H : Subgroup L)
    (derived : A.degree i = g → det.ker ≤ H)
    (circle : A.degree i = g → ∀ z : Kˣ, ∃ t ∈ H,
      (det t:K) = (Matrix.diagonal (Sum.elim (fun _ : Fin p => (z:K))
        (fun _ : Fin q => (↑(z⁻¹):K)))).det)
    (listed : A.degree i = g → H ≠ ⊤) : Signature g (2*p) := by
  refine .unitary p q hq hp (dim ▸ A.degree_le i) rfl ?_
  intro he
  have hh := dim.trans he
  by_contra hn
  exact listed hh (full_group det H (derived hh) p q (by omega) (circle hh))

end Constituents
end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.Constituents.single
#print axioms Nilsson.FourSharp.Constituents.unique
#print axioms Nilsson.FourSharp.Constituents.fixed
#print axioms Nilsson.FourSharp.Constituents.linear
