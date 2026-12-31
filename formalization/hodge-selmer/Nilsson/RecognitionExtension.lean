module

public import Nilsson.RecognitionAverage

/-! Geometric points over an algebraically closed extension suffice
for the rational tensor equations. All averaging is over the base field. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix MvPolynomial

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I]
variable (D : Family K I)
variable {n : ℕ} (v : Tensor K I n) (L : Type*) [Field L] [Algebra K L]

def GeometricFix : Prop :=
  ∀ g : Matrix I I L, Fix D g → power g n *ᵥ base L v = base L v

variable [IsAlgClosed L]

theorem over_nil (h : GeometricFix D v L) (i : Word I n) :
    IsNilpotent (displacement (power (universal D) n) v i) := by
  have he : defect v i ∈ (relations D).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=L),mem_vanishingIdeal_iff]
    intro x hx
    rw [relations,zeroLocus_span] at hx
    have hg := (satisfies D (aeval x)).mpr hx
    rw [defect_map,displacement,h _ hg,sub_self]
    rfl
  obtain ⟨m,hm⟩ := he
  refine ⟨m,?_⟩
  rw [universal,← defect_map,← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hm

variable [CharZero K] [DecidableEq I]

theorem over_exact (hc : Perfect D) (h : GeometricFix D v L) (i : Word I n) :
    defect v i ∈ relations D := by
  have he := reduced _ (displacement_independent D v hc) (over_nil D v L h)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change mk D (defect v i) = 0
  rw [defect_map]
  exact he i

theorem over_recover (P : System K I) (hs : Symmetric P) (hc : Perfect D)
    (hp : Inserts D P) (h : Normalized P) (hv : GeometricFix D v L) : P n *ᵥ v = v := by
  ext i
  apply sub_eq_zero.mp
  rw [← avg_defect P hs h]
  exact avg_vanish D P hs hp _ (over_exact D v L hc hv i)

end Nilsson.Recognition

