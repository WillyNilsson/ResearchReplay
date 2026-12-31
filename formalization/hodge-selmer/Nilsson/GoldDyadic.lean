module

public import Nilsson.GoldMatch
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Ring

/-!
# Specialization of the four-corner integral test to ℤ₂

All the parity and inverse requirements of the abstract argument hold for
every 2-adic unit u. The ambient field for pairs of coefficients is ℚ₂.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld.Dyadic

abbrev integers : Subring ℚ_[2] := PadicInt.subring 2
def red : integers →+* ZMod 2 := PadicInt.toZMod

private theorem half (x : ℤ_[2]) (hx : PadicInt.toZMod x = 0) :
    (x : ℚ_[2]) / 2 ∈ integers := by
  have hm : x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[2] →+* ZMod 2) := hx
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨y, he⟩ := hm
  have xy : (x : ℚ_[2]) = 2 * (y : ℚ_[2]) := by
    have q := congrArg PadicInt.Coe.ringHom he
    rw [map_mul, map_natCast, Nat.cast_ofNat] at q
    exact q
  rw [xy, mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
  exact y.property

theorem residue : Residue red := by
  intro x hx
  exact half x hx

private theorem unit_of_nonzero (x : ℤ_[2]) (hx : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra he
  apply hx
  change x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[2] →+* ZMod 2)
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact he

private theorem inv_mem (x : integers) (h : IsUnit x) :
    (x : ℚ_[2]) ≠ 0 ∧ (x : ℚ_[2])⁻¹ ∈ integers := by
  have hx : (x : ℚ_[2]) ≠ 0 := (h.map integers.subtype).ne_zero
  refine ⟨hx, ?_⟩
  obtain ⟨y, he⟩ := h.exists_right_inv
  have hxy : (x : ℚ_[2]) * (y : ℚ_[2]) = 1 := congrArg integers.subtype he
  rw [inv_eq_of_mul_eq_one_right hxy]
  exact y.property

theorem ramified (u : integers) (hu : IsUnit u) : Ramified integers (u : ℚ_[2]) := by
  have u1 : red u = 1 := by
    have hz := (hu.map red).ne_zero
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hz
  have odd : ((u : ℚ_[2]) - 1)/2 ∈ integers :=
    (residue.iff_eq u 1).mp (u1.trans (map_one red).symm)
  have hn : IsUnit (1 - 2*u) := by
    have hz : red (1 - 2*u) ≠ 0 := by
      rw [map_sub, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul,
        sub_zero, map_one]
      exact one_ne_zero
    let v : ℤ_[2] := u
    exact unit_of_nonzero (1 - 2*v) hz
  exact ⟨u.property, odd, (inv_mem u hu).1, (inv_mem u hu).2,
    (inv_mem _ hn).1, (inv_mem _ hn).2⟩


/-- The four-corner integral test over the manuscript's actual coefficient
ring, for a unit u and arbitrary finite old regular fiber. -/
theorem square_test {G : Type*} [Fintype G] (u : ℤ_[2]ˣ)
    (m : Fin 4 → Matched residue G)
    (h₁ : (m 0).bits + (m 1).bits ≠ 0) (h₂ : (m 2).bits + (m 3).bits ≠ 0)
    (hne : (m 0).bits + (m 1).bits ≠ (m 2).bits + (m 3).bits) :
    let x := fun i => (m i).square
    let d := ((u : ℤ_[2]) : ℚ_[2])
    (∀ i, x i ∈ regularLattice integers G ∧
      ∀ y ∈ regularLattice integers G, sumWeil y (regularC d (x i)) ∈ integers) ∧
    ∃ z : integers, (z : ℚ_[2]) = sumWeil (x 0 + x 1) (regularC d (x 2 + x 3)) +
      sumWeil (regularC d (x 0 + x 1)) (x 2 + x 3) ∧ red z = 1 :=
  four_corner_test (ramified (u : ℤ_[2]) u.isUnit) m h₁ h₂ hne

end Nilsson.Goldfeld.Dyadic
end

