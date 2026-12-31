import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# Abstract multiplicativity of a descending filtration (ChowFiltration)

This is an abstract version of the downward-induction argument in the source
("Induct downwards on the sum of the filtration indices, starting above twice
the dimension. Move one cycle ..."). No Chow groups, `K`-theory or Serre's Tor
formula are used.

The geometric input is isolated as the explicit hypothesis `hmove`. For
`x ∈ F i` and `y ∈ F j` it asks for representatives `x'` and `y'` with
`x ≡ x' (mod F (i+1))` and `y ≡ y' (mod F (j+1))` such that `x' * y' ∈ F (i+j)`.
This plays the role of moving to proper intersection.

We do NOT assume that `F` is compatible with multiplication. That is the
conclusion. No induction hypothesis is built into the statements.
-/

namespace ChowFiltration

variable {R : Type*} [Ring R]

/-- Multiplicativity of the filtration, proved by downward induction on `i + j`
starting above `2 * D`. -/
theorem mul_mem_of_move (F : ℕ → AddSubgroup R) (D : ℕ)
    (hanti : ∀ i, F (i + 1) ≤ F i)
    (hvan : ∀ i, D < i → F i = ⊥)
    (hmove : ∀ i j (x y : R), x ∈ F i → y ∈ F j →
      ∃ x' y', x - x' ∈ F (i + 1) ∧ y - y' ∈ F (j + 1) ∧ x' * y' ∈ F (i + j)) :
    ∀ i j (x y : R), x ∈ F i → y ∈ F j → x * y ∈ F (i + j) := by
  have key : ∀ t i j (x y : R), 2 * D + 1 ≤ i + j + t →
      x ∈ F i → y ∈ F j → x * y ∈ F (i + j) := by
    intro t
    induction t with
    | zero =>
      intro i j x y h hx hy
      by_cases hi : D < i
      · rw [hvan i hi, AddSubgroup.mem_bot] at hx
        rw [hx, zero_mul]
        exact zero_mem _
      · have hj : D < j := by omega
        rw [hvan j hj, AddSubgroup.mem_bot] at hy
        rw [hy, mul_zero]
        exact zero_mem _
    | succ t ih =>
      intro i j x y h hx hy
      obtain ⟨x', y', hx', hy', hxy⟩ := hmove i j x y hx hy
      have hx'mem : x' ∈ F i := by
        have : x - (x - x') ∈ F i := sub_mem hx (hanti i hx')
        rwa [sub_sub_cancel] at this
      have h1 : (x - x') * y ∈ F (i + 1 + j) := ih (i + 1) j _ _ (by omega) hx' hy
      have h2 : x' * (y - y') ∈ F (i + (j + 1)) := ih i (j + 1) _ _ (by omega) hx'mem hy'
      have e : x * y = x' * y' + ((x - x') * y + x' * (y - y')) := by noncomm_ring
      rw [e]
      refine add_mem hxy (add_mem ?_ ?_)
      · apply hanti (i + j)
        rw [show i + j + 1 = i + 1 + j by omega]
        exact h1
      · apply hanti (i + j)
        rw [show i + j + 1 = i + (j + 1) by omega]
        exact h2
  intro i j x y hx hy
  exact key (2 * D + 1) i j x y (by omega) hx hy

/-- Invariance of products modulo the deeper filtration: changing representatives
one step deeper changes the product one step deeper. -/
theorem mul_sub_mul_mem (F : ℕ → AddSubgroup R) (D : ℕ)
    (hanti : ∀ i, F (i + 1) ≤ F i)
    (hvan : ∀ i, D < i → F i = ⊥)
    (hmove : ∀ i j (x y : R), x ∈ F i → y ∈ F j →
      ∃ x' y', x - x' ∈ F (i + 1) ∧ y - y' ∈ F (j + 1) ∧ x' * y' ∈ F (i + j))
    (i j : ℕ) (x₁ x₂ y₁ y₂ : R)
    (hx₂ : x₂ ∈ F i) (hy₁ : y₁ ∈ F j)
    (hx : x₁ - x₂ ∈ F (i + 1)) (hy : y₁ - y₂ ∈ F (j + 1)) :
    x₁ * y₁ - x₂ * y₂ ∈ F (i + j + 1) := by
  have hm := mul_mem_of_move F D hanti hvan hmove
  have h1 : (x₁ - x₂) * y₁ ∈ F (i + 1 + j) := hm _ _ _ _ hx hy₁
  have h2 : x₂ * (y₁ - y₂) ∈ F (i + (j + 1)) := hm _ _ _ _ hx₂ hy
  have e : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by noncomm_ring
  rw [e]
  refine add_mem ?_ ?_
  · rw [show i + j + 1 = i + 1 + j by omega]
    exact h1
  · rw [show i + j + 1 = i + (j + 1) by omega]
    exact h2

/-- Congruence modulo `F n`, as a setoid on `R`. -/
def rel (F : ℕ → AddSubgroup R) (n : ℕ) : Setoid R where
  r a b := a - b ∈ F n
  iseqv :=
    { refl := fun a => by
        show a - a ∈ F n
        rw [sub_self]
        exact zero_mem _
      symm := fun {a b} h => by
        show b - a ∈ F n
        rw [← neg_sub]
        exact neg_mem h
      trans := fun {a b c} h1 h2 => by
        show a - c ∈ F n
        have := add_mem h1 h2
        rwa [sub_add_sub_cancel] at this }

/-- The leading product of representatives, as a class modulo `F (i+j+1)`. -/
def leadProd (F : ℕ → AddSubgroup R) (i j : ℕ) (x y : R) :
    Quotient (rel F (i + j + 1)) :=
  Quotient.mk _ (x * y)

/-- Well-definedness of the leading product: it depends only on the classes
of the representatives modulo the next filtration step. -/
theorem leadProd_well_defined (F : ℕ → AddSubgroup R) (D : ℕ)
    (hanti : ∀ i, F (i + 1) ≤ F i)
    (hvan : ∀ i, D < i → F i = ⊥)
    (hmove : ∀ i j (x y : R), x ∈ F i → y ∈ F j →
      ∃ x' y', x - x' ∈ F (i + 1) ∧ y - y' ∈ F (j + 1) ∧ x' * y' ∈ F (i + j))
    (i j : ℕ) (x₁ x₂ y₁ y₂ : R)
    (hx₂ : x₂ ∈ F i) (hy₁ : y₁ ∈ F j)
    (hx : x₁ - x₂ ∈ F (i + 1)) (hy : y₁ - y₂ ∈ F (j + 1)) :
    leadProd F i j x₁ y₁ = leadProd F i j x₂ y₂ :=
  Quotient.sound (mul_sub_mul_mem F D hanti hvan hmove i j x₁ x₂ y₁ y₂ hx₂ hy₁ hx hy)

/-- Comparison with a prescribed leading product `p ∈ R`. If moved
representatives have product congruent to `p` modulo `F (i+j+1)`, then so does
the original product. -/
theorem mul_sub_prescribed_mem (F : ℕ → AddSubgroup R) (D : ℕ)
    (hanti : ∀ i, F (i + 1) ≤ F i)
    (hvan : ∀ i, D < i → F i = ⊥)
    (hmove : ∀ i j (x y : R), x ∈ F i → y ∈ F j →
      ∃ x' y', x - x' ∈ F (i + 1) ∧ y - y' ∈ F (j + 1) ∧ x' * y' ∈ F (i + j))
    (i j : ℕ) (x x' y y' p : R)
    (hxF : x ∈ F i) (hy : y ∈ F j)
    (hx : x - x' ∈ F (i + 1)) (hyy : y - y' ∈ F (j + 1))
    (hp : x' * y' - p ∈ F (i + j + 1)) :
    x * y - p ∈ F (i + j + 1) := by
  have hx'mem : x' ∈ F i := by
    have : x - (x - x') ∈ F i := sub_mem hxF (hanti i hx)
    rwa [sub_sub_cancel] at this
  have h := mul_sub_mul_mem F D hanti hvan hmove i j x x' y y' hx'mem hy hx hyy
  have := add_mem h hp
  rwa [sub_add_sub_cancel] at this

-- Scope: abstract multiplicativity of a descending filtration vanishing above D,
-- given the moving hypothesis `hmove`.
#print axioms ChowFiltration.mul_mem_of_move
-- Scope: products are invariant modulo the next filtration step.
#print axioms ChowFiltration.mul_sub_mul_mem
-- Scope: the leading product on representatives is well defined.
#print axioms ChowFiltration.leadProd_well_defined
-- Scope: comparison with a prescribed leading product in R.
#print axioms ChowFiltration.mul_sub_prescribed_mem

end ChowFiltration
