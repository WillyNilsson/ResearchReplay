module

public import Nilsson.FiniteCycleLie
public import Nilsson.FiniteCycleTheory

/-!
# Passing from the connected classical action to the product group

The connected-group input is the usual integration of the Lie
generators. The remaining argument is a group calculation. In
orthogonal degree a single reflection supplies the missing determinant.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

variable {J Q K : Type*} [Group J] [Group Q] [Field K]

theorem reflection (G : Subgroup (J × Q)) (det : J →* K)
    (sign : ∀ j, det j = 1 ∨ det j = -1)
    (connected : ∀ j, det j = 1 → (j,1) ∈ G)
    (reversing : ∃ r : J, det r = -1 ∧ (r,1) ∈ G) :
    ∀ j, (j,1) ∈ G := by
  obtain ⟨r,hr,hg⟩ := reversing
  intro j
  rcases sign j with h|h
  · exact connected _ h
  have he := connected (j*r) (by rw [map_mul,h,hr,neg_mul_neg,one_mul])
  simpa using G.mul_mem he (G.inv_mem hg)

theorem product (G : Subgroup (J × Q)) (full : ∀ j, (j,1) ∈ G)
    (onto : ∀ q : Q, ∃ j, (j,q) ∈ G) : G = ⊤ := by
  apply eq_top_iff.mpr
  rintro ⟨j,q⟩ _
  obtain ⟨k,hk⟩ := onto q
  simpa using G.mul_mem (full (j*k⁻¹)) hk

theorem orthogonal_product (G : Subgroup (J × Q)) (det : J →* K)
    (sign : ∀ j, det j = 1 ∨ det j = -1)
    (connected : ∀ j, det j = 1 → (j,1) ∈ G)
    (reversing : ∃ r : J, det r = -1 ∧ (r,1) ∈ G)
    (onto : ∀ q : Q, ∃ j, (j,q) ∈ G) : G = ⊤ :=
  product G (reflection G det sign connected reversing) onto

end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.product
#print axioms Nilsson.FiniteCycle.orthogonal_product
