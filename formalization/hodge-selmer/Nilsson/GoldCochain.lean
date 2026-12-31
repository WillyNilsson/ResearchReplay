module

public import Nilsson.GoldMatch
import Mathlib.Tactic.Ring

/-!
# The divided difference of horizontally matched cochains

Prove (S7) by subtraction of the integral real-coordinate cocycle
equations and cancellation of 2 before reduction. In particular
differences of the W-cochains for a fixed f are honest cocycles, as
needed when bounding the cost of the vertical match in §10.4.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld

variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {ρ : O →+* ZMod 2}
variable {Γ G : Type*} [Mul Γ]

/-- Short notation for the common regular action on indices. In the
application σ γ sends an index to its preimage under γ. -/
abbrev PermAction (Γ G : Type*) := Γ → Equiv.Perm G

/-- Only the equations on the real coordinates are needed. The untwisted
action there is s a + 2t b (in the CM case t = u v with the common sign).
The extra sign for the second cocycle is 1 − 2η. -/
structure Horizontal (σ : PermAction Γ G) (η : Γ → O) (p : Γ → Row ρ G) where
  s : Γ → O
  t : Γ → O
  unit : ∀ γ, ρ (s γ) = 1
  first : ∀ γ δ i, (p (γ*δ)).a₀ i =
    (p γ).a₀ i + (s γ * (p δ).a₀ (σ γ i) + 2*t γ * (p δ).b₀ (σ γ i))
  second : ∀ γ δ i, (p (γ*δ)).a₁ i =
    (p γ).a₁ i + (1 - 2*η γ) * (s γ * (p δ).a₁ (σ γ i) + 2*t γ * (p δ).b₁ (σ γ i))

/-- The cocycle equation in the regular module with this action. -/
def RegularCocycle (σ : PermAction Γ G) (a : Γ → G → ZMod 2) : Prop :=
  ∀ γ δ i, a (γ*δ) i = a γ i + a δ (σ γ i)

namespace Horizontal

variable {σ : PermAction Γ G} {η : Γ → O} {p q : Γ → Row ρ G}

omit [CharZero K] in
theorem f_cocycle (hp : Horizontal σ η p) : RegularCocycle σ (fun γ => (p γ).f) := by
  intro γ δ i
  simp only [Row.f, hp.first, map_add, map_mul, hp.unit, map_ofNat,
    show (2 : ZMod 2) = 0 by decide, zero_mul, one_mul, add_zero]

theorem carry_product (hp : Horizontal σ η p) (hρ : Residue ρ) (γ δ : Γ) (i : G) :
    (p (γ*δ)).carry hρ i =
      (p γ).carry hρ i + hp.s γ * (p δ).carry hρ (σ γ i) +
      hp.t γ * ((p δ).b₁ (σ γ i) - (p δ).b₀ (σ γ i)) -
      η γ * (hp.s γ * (p δ).a₁ (σ γ i) + 2*hp.t γ * (p δ).b₁ (σ γ i)) := by
  apply mul_left_cancel₀ (show (2 : O) ≠ 0 by exact two_ne_zero)
  rw [Row.twice_carry, hp.first, hp.second, mul_sub (2 : O), mul_add (2 : O), mul_add (2 : O),
    Row.twice_carry, mul_left_comm (2 : O) (hp.s γ), Row.twice_carry]
  ring

/-- Manuscript (S7), dV = η ∪ f, pointwise on the regular fiber. -/
theorem S7 (hp : Horizontal σ η p) (hρ : Residue ρ) (γ δ : Γ) (i : G) :
    (p (γ*δ)).V hρ i = (p γ).V hρ i + (p δ).V hρ (σ γ i) +
      ρ (η γ) * (p δ).f (σ γ i) := by
  have neg (x : ZMod 2) : -x = x := by
    apply neg_eq_of_add_eq_zero_right
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  simp only [Row.V, Row.f, hp.carry_product, map_sub, map_mul, map_add, map_ofNat,
    show (2 : ZMod 2) = 0 by decide, hp.unit, one_mul, zero_mul,
    (p δ).h₁, (p δ).h₀, sub_self, mul_zero, add_zero, (p δ).same]
  rw [sub_eq_add_neg, neg]


variable [Fintype G]

/-- The extra differential in (S4), including the scalar case δ = 0. -/
def Second (κ : Γ → ZMod 2) (p : Γ → Row ρ G) : Prop :=
  ∀ γ δ, (p (γ*δ)).H = (p γ).H + (p δ).H + κ γ * (p δ).χ

theorem W_product (hp : Horizontal σ η p) (hρ : Residue ρ)
    {κ : Γ → ZMod 2} (hh : Second κ p) (γ δ : Γ) (i : G) :
    (p (γ*δ)).W hρ i = (p γ).W hρ i + (p δ).W hρ (σ γ i) +
      (ρ (η γ) * (p δ).f (σ γ i) + κ γ * (p δ).χ) := by
  unfold Row.W
  rw [hp.S7, hh]
  ring

/-- S7 implies that the second part of the vertical matching variable
ranges over a translate of the space of actual cocycles for fixed f. -/
theorem diff_cocycle (hp : Horizontal σ η p) (hq : Horizontal σ η q) (hρ : Residue ρ)
    {κ : Γ → ZMod 2} (hp' : Second κ p) (hq' : Second κ q)
    (hf : ∀ γ, (p γ).f = (q γ).f) :
    RegularCocycle σ (fun γ => (p γ).W hρ - (q γ).W hρ) := by
  intro γ δ i
  have hc : (p δ).χ = (q δ).χ := by unfold Row.χ; rw [hf]
  simp only [Pi.sub_apply, hp.W_product hρ hp', hq.W_product hρ hq', hf δ, hc]
  ring

end Horizontal

/-- Local integral equations at an ordinary split position, on the
components before and after the horizontal match. The mixed coefficient
is even. This is the precise parity condition used in deriving the V-row. -/
structure SplitEquations (p F : Row ρ G) (s t : O) : Prop where
  first : ∀ i, F.a₀ i = s * p.a₀ i + 2*t * p.b₀ i
  second : ∀ i, F.a₁ i = s * p.a₁ i + 2*t * p.b₁ i

namespace SplitEquations

variable {p F : Row ρ G} {s t : O}

omit [CharZero K] in
theorem f_row (h : SplitEquations p F s t) (i : G) : F.f i = ρ s * p.f i := by
  simp only [Row.f, h.first, map_add, map_mul, map_ofNat,
    show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

theorem V_row (h : SplitEquations p F s t) (hρ : Residue ρ) (i : G) :
    F.V hρ i = ρ s * p.V hρ i := by
  have hdiv : F.carry hρ i = s * p.carry hρ i + t * (p.b₁ i - p.b₀ i) := by
    apply mul_left_cancel₀ (show (2 : O) ≠ 0 by exact two_ne_zero)
    rw [Row.twice_carry, mul_add (2 : O), mul_left_comm (2 : O) s,
      Row.twice_carry, h.first, h.second]
    ring
  simp only [Row.V, hdiv, map_add, map_mul, map_sub, p.h₀, p.h₁, sub_self, mul_zero, add_zero]

variable [Fintype G]

theorem W_row (h : SplitEquations p F s t) (hρ : Residue ρ)
    (B : ZMod 2) (hh : F.H = ρ s * p.H + B * p.χ) (i : G) :
    F.W hρ i = ρ s * p.W hρ i + B * p.χ := by
  unfold Row.W
  rw [h.V_row, hh]
  ring

end SplitEquations


omit [CharZero K] in
/-- The sum of the two second coordinates is an ordinary character
after matching f. This uses precisely dH = κ ∪ χ for the two samples. -/
theorem sum_character [Fintype G] {κ : Γ → ZMod 2} {p q : Γ → Row ρ G}
    (hp : Horizontal.Second κ p) (hq : Horizontal.Second κ q)
    (hf : ∀ γ, (p γ).f = (q γ).f) (γ δ : Γ) :
    (p (γ*δ)).H + (q (γ*δ)).H =
      ((p γ).H + (q γ).H) + ((p δ).H + (q δ).H) := by
  have hc : (p δ).χ = (q δ).χ := by unfold Row.χ; rw [hf]
  rw [hp, hq, hc]
  have z : (2 : ZMod 2) = 0 := by decide
  calc
    _ = ((p γ).H + (q γ).H) + ((p δ).H + (q δ).H) + 2 * κ γ * (q δ).χ := by ring
    _ = _ := by rw [z, zero_mul, zero_mul, add_zero]

end Nilsson.Goldfeld
end

