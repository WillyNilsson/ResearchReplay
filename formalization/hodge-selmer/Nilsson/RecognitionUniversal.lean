module

public import Nilsson.RecognitionPoints
public import Nilsson.RecognitionCoform

/-! Characteristic-zero tensor stabilizers. To test fixation of an
individual tensor it is enough to check field-valued matrices. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix MvPolynomial

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I]
variable (D : Family K I)
open scoped TensorProduct

variable [DecidableEq I] {n : ℕ} (v : Tensor K I n)

theorem ratio (hc : Perfect D) :
    ∃ f : RingOf D →ₐ[K] RingOf D ⊗[K] RingOf D,
      (universal D).map (second K (RingOf D)) * (universal D).map f =
      (universal D).map (first K (RingOf D)) := by
  let g := universal D
  let a := g.map (second K (RingOf D))
  let b := g.map (first K (RingOf D))
  have ha : Fix D a := Fix.extend D g (universal_fix D) _
  have hb : Fix D b := Fix.extend D g (universal_fix D) _
  obtain ⟨r,hr,hr'⟩ := inverse_exists D a hc ha
  have he := Fix.mul D r b (Fix.inverse D a r hr ha) hb
  obtain ⟨f,hf⟩ := specialize D _ he
  refine ⟨f,?_⟩
  rw [hf]
  change a * (r*b) = b
  rw [← Matrix.mul_assoc,hr',one_mul]

theorem displacement_independent (hc : Perfect D) :
    Independent (displacement (power (universal D) n) v) K := by
  obtain ⟨f,hf⟩ := ratio D hc
  apply independent _ _ f
  rw [← power_alg,← power_alg,← power_alg,← power_mul,hf]

variable [CharZero K] [IsAlgClosed K]

theorem equations_exact (hc : Perfect D) (h : Pointwise D v) (i : Word I n) :
    defect v i ∈ relations D := by
  have he := reduced _ (displacement_independent D v hc) (point_nil D v h)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change mk D (defect v i) = 0
  rw [defect_map]
  exact he i

theorem geometric (hc : Perfect D) (h : Pointwise D v) (g : Matrix I I A) (hg : Fix D g) :
    power g n *ᵥ base A v = base A v := by
  obtain ⟨f,hf⟩ := specialize D _ hg
  rw [← hf,power_alg]
  apply sub_eq_zero.mp
  change displacement ((power (universal D) n).map f) v = 0
  rw [← displacement_map]
  ext i
  rw [Function.comp_apply,universal,← defect_map _ _ (mk D)]
  exact (congrArg f (show mk D (defect v i) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (equations_exact D v hc h i))).trans (map_zero f)

end Nilsson.Recognition

