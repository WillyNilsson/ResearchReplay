module

public import Nilsson.GoldDual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Four-corner polar and the split-test input

Compute (S3) directly as a reduction of the integral switch pairing.
Use the result for old regular fibers of arbitrary finite cardinality.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld
open Corner

variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {u : K}

omit [CharZero K] in
theorem weil_swap (x y : Square K) : weil x y = -weil y x := by
  unfold weil
  ring

/-- The polar in characteristic zero. Only the two corners with i=0 remain. -/
theorem effective_trace (hu : u ≠ 0) (x y : Square K) :
    u * (weil x (C u y) + weil (C u x) y) =
      (x c00).1 * (y c00).2 - (x c00).2 * (y c00).1 +
      ((x c01).1 * (y c01).2 - (x c01).2 * (y c01).1) := by
  rw [weil_swap (C u x) y, S2 hu, S2 hu]
  unfold numerator
  field_simp
  ring

/-- The polar as an element of the coefficient subring. -/
def polar (hu : Ramified O u) {x y : Square K} (hx : S1 O x) (hy : S1 O y) : O :=
  ⟨weil x (C u y) + weil (C u x) y, O.add_mem ((duality hu y).mpr hy x hx)
    (by rw [weil_swap]; exact O.neg_mem ((duality hu x).mpr hx y hy))⟩

namespace S1
variable {x : Square K}

def re (hx : S1 O x) (i : Corner) : O := ⟨(x i).1, (hx.integral i).1⟩
def im (hx : S1 O x) (i : Corner) : O := ⟨(x i).2, (hx.integral i).2⟩

end S1

variable (ρ : O →+* ZMod 2)

theorem red_eq {x y : O} (h : ((x : K) - (y : K)) / 2 ∈ O) : ρ x = ρ y := by
  let z : O := ⟨((x : K) - (y : K)) / 2, h⟩
  have he : x - y = 2*z := by
    apply Subtype.ext
    change (x : K) - (y : K) = 2 * (((x : K) - (y : K)) / 2)
    ring
  apply sub_eq_zero.mp
  rw [← map_sub, he, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem red_unit (hu : Ramified O u) : ρ ⟨u, hu.integral⟩ = 1 :=
  (red_eq ρ (x := ⟨u, hu.integral⟩) (y := 1) hu.odd).trans (map_one ρ)

omit [CharZero K] in
private theorem sub_two (a b : ZMod 2) : a - b = a + b := by
  have hz : -b = b := by
    apply neg_eq_of_add_eq_zero_right
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [sub_eq_add_neg, hz]

/-- (S3) on one regular component. -/
theorem S3 (hu : Ramified O u) {x y : Square K} (hx : S1 O x) (hy : S1 O y) :
    ρ (polar hu hx hy) =
      ρ (hx.re c00) * (ρ (hy.im c00) + ρ (hy.im c01)) +
      ρ (hy.re c00) * (ρ (hx.im c00) + ρ (hx.im c01)) := by
  have he : (⟨u, hu.integral⟩ : O) * polar hu hx hy =
      hx.re c00 * hy.im c00 - hx.im c00 * hy.re c00 +
      (hx.re c01 * hy.im c01 - hx.im c01 * hy.re c01) :=
    Subtype.ext (effective_trace hu.unit x y)
  have ex : ρ (hx.re c01) = ρ (hx.re c00) := red_eq ρ hx.cross
  have ey : ρ (hy.re c01) = ρ (hy.re c00) := red_eq ρ hy.cross
  have h := congrArg ρ he
  simp only [map_mul, map_add, map_sub, sub_two, ex, ey, red_unit ρ hu, one_mul] at h
  rw [h]
  ring


variable {G : Type*} [Fintype G]

/-- Integral representative of the switched polar over the whole fiber. -/
def regularPolar (hu : Ramified O u) {x y : G → Square K}
    (hx : x ∈ regularLattice O G) (hy : y ∈ regularLattice O G) : O :=
  ∑ i, polar hu ((show ∀ j, S1 O (x j) from hx) i) ((show ∀ j, S1 O (y j) from hy) i)

theorem regularPolar_val (hu : Ramified O u) {x y : G → Square K}
    (hx : x ∈ regularLattice O G) (hy : y ∈ regularLattice O G) :
    (regularPolar hu hx hy : K) = sumWeil x (regularC u y) + sumWeil (regularC u x) y := by
  change O.subtype (regularPolar hu hx hy) = _
  rw [regularPolar, map_sum, sumWeil, sumWeil, ← Finset.sum_add_distrib]
  rfl

/-- (S3) for arbitrary labels, before imposing (S4). -/
theorem regular_S3 (hu : Ramified O u) {x y : G → Square K}
    (hx : ∀ i, S1 O (x i)) (hy : ∀ i, S1 O (y i)) :
    ρ (regularPolar (G := G) (x := x) (y := y) hu hx hy) =
      (∑ i, ρ ((hx i).re c00) * (ρ ((hy i).im c00) + ρ ((hy i).im c01))) +
      ∑ i, ρ ((hy i).re c00) * (ρ ((hx i).im c00) + ρ ((hx i).im c01)) := by
  change ρ (∑ i, polar hu (hx i) (hy i)) = _
  rw [map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => S3 ρ hu (hx i) (hy i)

/-- The two bits remaining after matching vertically. The second is H₀+H₁,
common to every component as follows from (S4). -/
structure Label (x : G → Square K) (χ H : ZMod 2) : Prop where
  mem : ∀ i, S1 O (x i)
  aug : ∑ i, ρ ((mem i).re c00) = χ
  common : ∀ i, ρ ((mem i).im c00) + ρ ((mem i).im c01) = H

variable {ρ}
variable {x y : G → Square K} {χ H χ' H' : ZMod 2}

theorem Label.add (hx : Label ρ x χ H) (hy : Label ρ y χ' H') :
    Label ρ (x + y) (χ + χ') (H + H') := by
  refine ⟨fun i => (hx.mem i).add (hy.mem i), ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg₂ (· + ·) hx.aug hy.aug)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_add]
    rfl
  · intro i
    refine Eq.trans ?_ (congrArg₂ (· + ·) (hx.common i) (hy.common i))
    change ρ ((hx.mem i).im c00 + (hy.mem i).im c00) +
      ρ ((hx.mem i).im c01 + (hy.mem i).im c01) = _
    rw [map_add, map_add]
    ring

/-- The polar reduces to the alternating determinant of the final two bits. -/
theorem Label.polar_eq (hu : Ramified O u) (hx : Label ρ x χ H) (hy : Label ρ y χ' H') :
    ρ (regularPolar (G := G) (x := x) (y := y) hu hx.mem hy.mem) = χ * H' + χ' * H := by
  rw [regular_S3 ρ hu hx.mem hy.mem]
  simp only [hx.common, hy.common, ← Finset.sum_mul, hx.aug, hy.aug]

/-- Distinct nonzero differences in the final binary plane give a unit polar. -/
theorem det_one {a b c d : ZMod 2} (hx : (a,b) ≠ (0,0)) (hy : (c,d) ≠ (0,0))
    (hne : (a,b) ≠ (c,d)) : a*d + c*b = 1 := by
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bit a with rfl | rfl <;> rcases bit b with rfl | rfl <;>
    rcases bit c with rfl | rfl <;> rcases bit d with rfl | rfl <;>
    first | exact (hx rfl).elim | exact (hy rfl).elim | exact (hne rfl).elim | decide

/-- The integral split-test input (P2) with identity conjugations.
The four labels may be any points whose two differences span the binary plane. -/
theorem P2 (hu : Ramified O u) {x₁ x₂ x₃ x₄ : G → Square K}
    {a b c d e f g h : ZMod 2}
    (h₁ : Label ρ x₁ a b) (h₂ : Label ρ x₂ c d)
    (h₃ : Label ρ x₃ e f) (h₄ : Label ρ x₄ g h)
    (h₁₂ : (a+c,b+d) ≠ (0,0)) (h₃₄ : (e+g,f+h) ≠ (0,0))
    (hne : (a+c,b+d) ≠ (e+g,f+h)) :
    ∃ z : O, (z : K) = sumWeil (x₁+x₂) (regularC u (x₃+x₄)) +
        sumWeil (regularC u (x₁+x₂)) (x₃+x₄) ∧ ρ z = 1 := by
  have p := h₁.add h₂
  have q := h₃.add h₄
  exact ⟨_, regularPolar_val (G := G) (x := x₁+x₂) (y := x₃+x₄) hu p.mem q.mem,
    (p.polar_eq hu q).trans (det_one h₁₂ h₃₄ hne)⟩

end Nilsson.Goldfeld
end

