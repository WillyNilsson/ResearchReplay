module

public import Nilsson.WaveNumerical
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Nilsson.HodgePairing

/-! The numerical and torsion conclusions of th:integral, conditional on
the geometric image assertion eq:integral. Clearing multiples uses the
universal denominator condition for localization of integral homology. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
open scoped nonZeroDivisors
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℚ V]
variable {X : Axis V} {D : Diagonal X} {ψ : Pairing V}

/-- Rational-valued trace on the diagonal wave kernels. -/
def RationalValues (D : Diagonal X) (ψ : Pairing V) : Prop :=
  ∀ k : ℤ, ∀ x ∈ D.closed k, ∀ y ∈ D.closed (-k), ∃ q : ℚ, ψ x y = q

def RationalValues.trace [IsScalarTower ℚ ℝ V] (h : RationalValues D ψ) :
    RationalTrace D ψ where
  B k := LinearMap.mk₂ ℚ (fun x y => Hodge.rationalPart ℝ (ψ x y))
    (by intro x y z; simp)
    (by
      intro t x y
      simp [← Rat.cast_smul_eq_qsmul ℝ t,LinearMap.smul_apply]
      simpa only [Rat.smul_def,smul_eq_mul] using
        map_smul (Hodge.rationalPart ℝ) t (ψ x y))
    (by intro x y z; simp)
    (by
      intro t x y
      simp [← Rat.cast_smul_eq_qsmul ℝ t]
      simpa only [Rat.smul_def,smul_eq_mul] using
        map_smul (Hodge.rationalPart ℝ) t (ψ x y))
  agree k x y := by
    change (Hodge.rationalPart ℝ (ψ x y) : ℝ) = ψ x y
    obtain ⟨q,hq⟩ := h k _ x.2 _ y.2
    rw [hq,Hodge.rationalPart_cast]

theorem Detects.perfect [IsScalarTower ℚ ℝ V] (hd : Detects D ψ) (h : RationalValues D ψ)
    (k : ℤ) : Function.Bijective (h.trace.B k) := h.trace.perfect hd k

/-- Graded integral groups A and geometric cycle labels C. The realization
ri identifies rational homology with localization at nonzero integers. -/
structure CycleModel (D : Diagonal X) (A C : ℤ → Type*) [∀ k, AddCommGroup (A k)] where
  ri : ∀ k, A k →ₗ[ℤ] D.G k
  localize : ∀ k, IsLocalizedModule ℤ⁰ (ri k)
  cl : ∀ k, C k → A k
  image : ∀ k a, X.E (ri k a) = 0 ↔ ∃ z, cl k z = a

namespace CycleModel
variable {A C : ℤ → Type*} [∀ k, AddCommGroup (A k)] (M : CycleModel D A C)

def value (k : ℤ) (z : C k) : V := M.ri k (M.cl k z)

theorem cycle (k : ℤ) (z : C k) : M.value k z ∈ D.closed k :=
  D.mem_closed.mpr ⟨(M.ri k _).2,(M.image k _).mpr ⟨z,rfl⟩⟩

theorem torsion (k : ℤ) (a : A k) : M.ri k a = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ n • a = 0 := by
  let := M.localize k
  rw [IsLocalizedModule.eq_zero_iff ℤ⁰]
  exact ⟨fun ⟨s,e⟩ => ⟨s.val,mem_nonZeroDivisors_iff_ne_zero.mp s.prop,e⟩,
    fun ⟨n,h,e⟩ => ⟨⟨n,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩,e⟩⟩

theorem clear (k : ℤ) {x : V} (hx : x ∈ D.closed k) :
    ∃ (n : ℤ), n ≠ 0 ∧ ∃ z : C k, M.value k z = n • x := by
  let := M.localize k
  obtain ⟨⟨a,s⟩,e⟩ := IsLocalizedModule.surj ℤ⁰ (M.ri k) ⟨x,hx.1⟩
  have eq : (M.ri k a : V) = (s:ℤ) • x := congrArg Subtype.val e.symm
  have h0 : X.E (M.ri k a) = 0 := by
    rw [eq,map_zsmul,(D.mem_closed.mp hx).2,smul_zero]
  obtain ⟨z,rfl⟩ := (M.image k a).mp h0
  exact ⟨s.val,mem_nonZeroDivisors_iff_ne_zero.mp s.prop,z,eq⟩

/-- Testing against integral cycles alone suffices on the entire
rational wave kernel. -/
theorem numerical (h : Detects D ψ) (k : ℤ) {x : V} (hx : x ∈ D.closed k) :
    (∀ z : C (-k), ψ x (M.value (-k) z) = 0) ↔ x = 0 := by
  constructor
  · intro test
    by_contra ne
    obtain ⟨y,hy,hne⟩ := h.nonzero hx ne
    obtain ⟨n,hn,z,e⟩ := M.clear (-k) hy
    have hh := test z
    rw [e,map_zsmul,zsmul_eq_mul] at hh
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hn) hne) hh
  rintro rfl z
  simp

/-- Integral test equality is homological equality modulo torsion. -/
theorem integral (h : Detects D ψ) (k : ℤ) (a b : C k) :
    (∀ z : C (-k), ψ (M.value k a) (M.value (-k) z) =
      ψ (M.value k b) (M.value (-k) z)) ↔
      ∃ n : ℤ, n ≠ 0 ∧ n • (M.cl k a - M.cl k b) = 0 := by
  have hc := (D.closed k).sub_mem (M.cycle k a) (M.cycle k b)
  rw [← M.torsion]
  have eq : M.ri k (M.cl k a - M.cl k b) = 0 ↔ M.value k a - M.value k b = 0 := by
    rw [map_sub]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  rw [eq,← M.numerical h k hc]
  simp only [map_sub,LinearMap.sub_apply,sub_eq_zero]

/-- The numerical implication in th:integral. The image of balanced
cycles is a hypothesis (CycleModel.image). All use of real positivity,
rationality, degree-one passage and integral torsion is included below. -/
theorem numerical_from_resolution
    {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℚ W]
    [IsScalarTower ℚ ℝ W] [IsScalarTower ℚ ℝ V]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    {X' Y' : Axis W} {D' : Diagonal X'} {ψ' : Pairing W}
    (f : DegreeOne D D' ψ ψ') (hx : Compatible X ψ) (hs : Separates ψ)
    (r : RationalCup D' Y') (a : Along X' Y') (b : Along Y' X')
    (hx' : Compatible X' ψ') (hy' : Compatible Y' ψ') (hs' : Separates ψ')
    (hp : Polarized X' Y' ψ') (rat : RationalValues D ψ) :
    (∀ k, Function.Bijective (rat.trace.B k)) ∧
    (∀ k, ∀ x ∈ D.closed k, (∀ z : C (-k), ψ x (M.value (-k) z) = 0) ↔ x = 0) ∧
    ∀ k (u v : C k), (∀ z : C (-k), ψ (M.value k u) (M.value (-k) z) =
      ψ (M.value k v) (M.value (-k) z)) ↔
      ∃ n : ℤ, n ≠ 0 ∧ n • (M.cl k u - M.cl k v) = 0 := by
  have hd := f.descend hx hx' hs (r.detects a b hx' hy' hs' hp)
  exact ⟨hd.perfect rat,fun k _ hx => M.numerical hd k hx,M.integral hd⟩

end CycleModel
end Nilsson.Wave
