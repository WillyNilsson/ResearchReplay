module

public import Nilsson.GoldBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The local CM boundary in the ramified square case

Use π² = 2u and the actual local boundary equation (eq:towerloc),
multiplied through by 2. At an inert position the equality of the two
horizontal residues *at Frobenius* gives one more power of two in the
difference at inertia, hence the vanishing of the carry V.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld
variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {ρ : O →+* ZMod 2}
  {Γ G : Type*} {p F : Row ρ G}

/-- A local CM coefficient (1−2α)+πv and common twisting factor (1−2ε).
The parameters are integral lifts. The sign case has ε equal to 0 or 1. -/
structure Boundary (u α v ε : O) (p F : Row ρ G) : Prop where
  a₀ : ∀ i, 2 * F.a₀ i =
    (1-(1-2*ε)*(1-2*α))*p.a₀ i - 2*u*(1-2*ε)*v*p.b₀ i
  a₁ : ∀ i, 2 * F.a₁ i =
    (1-(1-2*ε)*(1-2*α))*p.a₁ i - 2*u*(1-2*ε)*v*p.b₁ i
  b₀ : ∀ i, 2 * F.b₀ i =
    (1-(1-2*ε)*(1-2*α))*p.b₀ i - (1-2*ε)*v*p.a₀ i
  b₁ : ∀ i, 2 * F.b₁ i =
    (1-(1-2*ε)*(1-2*α))*p.b₁ i - (1-2*ε)*v*p.a₁ i

namespace Boundary
variable {u α v ε w : O}

def coeff (α ε : O) := ε + α - 2*ε*α

omit [CharZero K] in
theorem red_coeff (ρ : O →+* ZMod 2) (α ε : O) :
    ρ (coeff α ε) = ρ ε + ρ α := by
  simp only [coeff, map_sub, map_mul, map_add, map_ofNat, show (2 : ZMod 2) = 0 by decide,
    zero_mul, sub_zero]

omit [CharZero K] in
private theorem twice (α ε : O) : 1 - (1-2*ε)*(1-2*α) = 2*coeff α ε := by
  unfold coeff
  ring

theorem real_first (h : Boundary u α v ε p F) (i : G) :
    F.a₀ i = coeff α ε * p.a₀ i - u*(1-2*ε)*v*p.b₀ i := by
  apply mul_left_cancel₀ (show (2 : O) ≠ 0 from two_ne_zero)
  rw [h.a₀, twice]
  ring

theorem real_second (h : Boundary u α v ε p F) (i : G) :
    F.a₁ i = coeff α ε * p.a₁ i - u*(1-2*ε)*v*p.b₁ i := by
  apply mul_left_cancel₀ (show (2 : O) ≠ 0 from two_ne_zero)
  rw [h.a₁, twice]
  ring

/-- At split positions the coefficient v is even. This gives exactly the
even mixed coefficient needed for the real-coordinate carry equation. -/
theorem split (h : Boundary u α (2*w) ε p F) :
    SplitEquations p F (coeff α ε) (-u*(1-2*ε)*w) := by
  constructor <;> intro i
  · rw [h.real_first]
    ring
  · rw [h.real_second]
    ring

/-- (S5) before replacing the coordinate fᵢ by its augmentation. -/
theorem split_H (h : Boundary u α (2*w) ε p F) (i : G) :
    F.H = (ρ ε + ρ α) * p.H + ρ w * p.f i := by
  have he : F.b₀ i = coeff α ε * p.b₀ i - (1-2*ε)*w*p.a₀ i := by
    apply mul_left_cancel₀ (show (2 : O) ≠ 0 from two_ne_zero)
    rw [h.b₀, twice]
    ring
  have hh := congrArg ρ he
  simp only [map_sub, map_mul, map_one, red_coeff, map_ofNat, p.h₀, F.h₀,
    show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero, one_mul] at hh
  have neg (x : ZMod 2) : -x = x := by
    apply neg_eq_of_add_eq_zero_right
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [sub_eq_add_neg, neg] at hh
  exact hh

omit [CharZero K] in
theorem inert_f (h : Boundary u α v ε p F) (hv : ρ v = 1) : p.f = 0 := by
  funext i
  have hh := congrArg ρ (h.b₀ i)
  simp only [map_sub, map_mul, map_one, map_ofNat, hv, show (2 : ZMod 2) = 0 by decide,
    zero_mul, sub_zero, one_mul, sub_self, zero_sub, eq_neg_iff_add_eq_zero,
    zero_add] at hh
  exact hh

theorem inert_H (h : Boundary u α v ε p F) (hu : ρ u = 1) (hv : ρ v = 1) (i : G) :
    F.f i = p.H := by
  have he : ρ (p.a₀ i) = 0 := congrFun (h.inert_f hv) i
  have hh := congrArg ρ (h.real_first i)
  simp only [map_sub, map_mul, map_one, map_ofNat, hv, hu, he, p.h₀,
    show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero, one_mul, mul_zero, zero_sub] at hh
  have hneg : -p.H = p.H := by
    apply neg_eq_of_add_eq_zero_right
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  exact hh.trans hneg

/-- The extra horizontal carry vanishes on inert inertia. Both b-residues
are matched at inertia and at Frobenius. No condition on their lifts beyond
the actual boundary equations is required. -/
theorem inert_V (h : Boundary u α v ε p F) (hv : ρ v = 1) (hρ : Residue ρ) :
    p.V hρ = 0 := by
  funext i
  have he : F.b₁ i - F.b₀ i =
      coeff α ε * (p.b₁ i - p.b₀ i) - (1-2*ε)*v*p.carry hρ i := by
    apply mul_left_cancel₀ (show (2 : O) ≠ 0 from two_ne_zero)
    rw [mul_sub, h.b₁, h.b₀, twice, mul_sub (2 : O), mul_left_comm (2 : O) ((1-2*ε)*v),
      Row.twice_carry]
    ring
  have hh := congrArg ρ he
  simp only [map_sub, map_mul, map_one, map_ofNat, hv, p.h₁, p.h₀, F.h₁, F.h₀,
    show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero, one_mul, sub_self, mul_zero,
    zero_sub, eq_neg_iff_add_eq_zero, zero_add] at hh
  exact hh


end Boundary

variable [Fintype G] [Nonempty G]

omit [CharZero K] [Nonempty G] in
theorem Row.aug_single (p : Row ρ G) (ht : Subsingleton G) (i : G) : p.χ = p.f i := by
  unfold Row.χ
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    exact (hj (ht.elim _ _)).elim
  · simp

omit [CharZero K] [Nonempty G] in
theorem Row.aug_term (p : Row ρ G) {b : ZMod 2} (hb : b = 0 ∨ Subsingleton G) (i : G) :
    b * p.f i = b * p.χ := by
  rcases hb with rfl | h
  · rw [zero_mul, zero_mul]
  · rw [p.aug_single h i]

namespace Boundary
variable {u α v ε w : O}

theorem split_rows (h : Boundary u α (2*w) ε p F) (hw : ρ w = 0 ∨ Subsingleton G) :
    ∃ s t : O, ρ s = ρ ε + ρ α ∧ SplitEquations p F s t ∧
      F.H = ρ s * p.H + ρ w * p.χ := by
  obtain ⟨i⟩ := ‹Nonempty G›
  refine ⟨_, _, red_coeff _ _ _, h.split, ?_⟩
  rw [h.split_H i, red_coeff, p.aug_term hw i]

/-- At the inert positions the old regular group is trivial. -/
theorem inert_rows (h : Boundary u α v ε p F) (hu : ρ u = 1) (hv : ρ v = 1)
    (ht : Subsingleton G) (hρ : Residue ρ) :
    p.f = 0 ∧ p.V hρ = 0 ∧ p.H = F.χ := by
  obtain ⟨i⟩ := ‹Nonempty G›
  exact ⟨h.inert_f hv, h.inert_V hv hρ, (h.inert_H hu hv i).symm.trans (F.aug_single ht i).symm⟩

end Boundary

variable [Mul Γ]

/-- The parts of the global cocycle identities used here. On the first
horizontal sample multiplication is by c + πv, and the second has the
additional sign 1−2η. These coefficients include the original twist. -/
structure CMAction (u : O) (σ : PermAction Γ G) (η c v : Γ → O)
    (p : Γ → Row ρ G) : Prop where
  odd : ∀ γ, ρ (c γ) = 1
  scalar : ∀ γ, ρ (v γ) = 0 ∨ Subsingleton G
  first : ∀ γ δ i, (p (γ*δ)).a₀ i =
    (p γ).a₀ i + (c γ * (p δ).a₀ (σ γ i) + 2*u*v γ * (p δ).b₀ (σ γ i))
  second : ∀ γ δ i, (p (γ*δ)).a₁ i =
    (p γ).a₁ i + (1 - 2*η γ) * (c γ * (p δ).a₁ (σ γ i) + 2*u*v γ * (p δ).b₁ (σ γ i))
  imag : ∀ γ δ i, (p (γ*δ)).b₀ i =
    (p γ).b₀ i + (c γ * (p δ).b₀ (σ γ i) + v γ * (p δ).a₀ (σ γ i))

namespace CMAction
variable {u : O} {σ : PermAction Γ G} {η c v : Γ → O} {p : Γ → Row ρ G}

def horizontal (h : CMAction u σ η c v p) : Horizontal σ η p where
  s := c
  t := fun γ => u * v γ
  unit := h.odd
  first γ δ i := by rw [h.first, mul_assoc (2 : O) u]
  second γ δ i := by rw [h.second, mul_assoc (2 : O) u]

omit [CharZero K] in
theorem differential (h : CMAction u σ η c v p) : Horizontal.Second (ρ ∘ v) p := by
  obtain ⟨i⟩ := ‹Nonempty G›
  intro γ δ
  have he := congrArg ρ (h.imag γ δ i)
  simp only [map_add, map_mul, h.odd, Row.h₀, one_mul] at he
  rw [Function.comp_apply, ← (p δ).aug_term (h.scalar γ) (σ γ i)]
  exact he.trans (add_assoc _ _ _).symm

end CMAction

end Nilsson.Goldfeld
end

