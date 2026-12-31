module

public import Nilsson.AffineCoinvariants
public import Nilsson.AffineLattice
import Mathlib.Tactic.Ring

/-!
The real-target wave of generator loops is the sum of wedges of their
displacements and tangent coefficients. Its class in the exterior-square
coinvariants is unchanged by all cubical two-face boundaries.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

open Module exteriorPower

variable {m : ℕ}

def displacement (τ : Fin m → ℝ) (i : Fin m) :=
  axis (g i) + τ i • axis (k i)

def realRow (A : Cells ℚ m) (l : Axis m) : N m := fun a => A (l,a)

def waveSum (τ : Fin m → ℝ) (A : Cells ℚ m) : Square m :=
  (∑ i, plane (displacement τ i) (realRow A (g i))) +
  (∑ i, plane (axis (k i)) (realRow A (k i)))

theorem displacement_g (τ : Fin m → ℝ) (i j : Fin m) :
    displacement τ i (g j) = if j = i then 1 else 0 := by
  simp [displacement,g,k]

theorem displacement_k (τ : Fin m → ℝ) (i s : Fin m) :
    displacement τ i (k s) = if s = i then τ i else 0 := by
  simp [displacement,g,k,mul_ite]

theorem wave_horizontal (τ : Fin m → ℝ) (A : Cells ℚ m) (j t : Fin m) :
    test2 (g j) (g t) (waveSum τ A) = (A (g j,g t) : ℝ) - A (g t,g j) := by
  simp only [waveSum,map_add,map_sum,test2_plane,displacement_g,ite_mul,zero_mul,one_mul,
    Finset.sum_sub_distrib]
  simp [g,k,realRow]

theorem wave_mixed (τ : Fin m → ℝ) (A : Cells ℚ m) (j s : Fin m) :
    test2 (g j) (k s) (waveSum τ A) =
      (A (g j,k s) : ℝ) - A (k s,g j) - τ s * A (g s,g j) := by
  simp only [waveSum,map_add,map_sum,test2_plane,displacement_g,displacement_k,
    ite_mul,zero_mul,one_mul,Finset.sum_sub_distrib]
  simp [g,k,realRow,ite_mul]
  ring

abbrev Coinvariants (m : ℕ) := (Square m) ⧸ (relations2 m)

def wave (τ : Fin m → ℝ) (q : TangentH1 ℚ m) : Coinvariants m :=
  Submodule.Quotient.mk (waveSum τ (fill (normalEquiv ℚ m q)))

theorem wave_mk (τ : Fin m → ℝ) (A : cycles ℚ m) :
    wave τ (Submodule.Quotient.mk A) = Submodule.Quotient.mk (waveSum τ A.val) := by
  rw [wave,normalEquiv_mk,Submodule.Quotient.eq,square_iff]
  have h (j t : Fin m) : fill (normalize ℚ m A) (g j,g t) = A.val (g j,g t) :=
    normalized_J A j t
  constructor
  · intro j t
    rw [map_sub,wave_horizontal,wave_horizontal,h,h,sub_self]
  intro j s hs
  rw [map_sub,wave_mixed,wave_mixed,h,normalized_kept A _ ((kept_gk _ _).mpr hs),
    normalized_kept A _ (kept_kg s j),sub_self]

theorem wave_zero (τ : Fin m → ℝ) (q : TangentH1 ℚ m) :
    wave τ q = 0 ↔ WaveTest τ (normalEquiv ℚ m q) := by
  rw [wave,Submodule.Quotient.mk_eq_zero,square_iff,WaveTest]
  simp only [wave_horizontal,wave_mixed,Jn,dn,bn]

theorem wave_two (τ : Fin m → ℝ) (hτ : IrrationalParams τ) (q : TangentH1 ℚ m) :
    wave τ q = 0 ↔ ClassLift (· ∈ filtration m 2) q := by
  rw [wave_zero,wave_class_iff _ hτ]

theorem wave_full (τ : Fin m → ℝ) (q : TangentH1 ℚ m) :
    ClassLift (· = 0) q ↔ wave τ q = 0 ∧ ∀ j t, Jn (normalEquiv ℚ m q) j t = 0 := by
  rw [wave_zero,whole_wave_iff τ]

theorem integral_kernel (τ : Fin m → ℝ) (q : TangentH1 ℤ m) :
    q ∈ wholeSpace ℤ m ↔ wave τ (rationalize q) = 0 ∧
      ∀ j t, Jn (normalEquiv ℤ m q) j t = 0 := by
  rw [integral_wave_iff τ,wave_zero,rationalize_normal]

theorem late_witness (j : Fin m) (hj : j.val+1 = m) (hm : 2 ≤ m)
    (c : ℤ) (hc : c ≠ 0) (τ : Fin m → ℝ) (hτ : IrrationalParams τ) :
    let q := rationalize (c • generator j hj)
    wave τ q = 0 ∧ ¬ ClassLift (· = 0) q ∧
      ∀ r ≥ 2, ClassLift (· ∈ filtration m r) q ↔ r ≤ m := by
  dsimp only
  rw [wave_zero]
  exact integral_late j hj hm c hc τ hτ

end Nilsson.Affine
