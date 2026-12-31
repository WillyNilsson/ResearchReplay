module

public import Nilsson.RecognitionCoordinates

/-! The universal property and the Nullstellensatz for the displacement
of a tensor fixed by every geometric point. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix MvPolynomial

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I]
variable (D : Family K I)

theorem specialize (g : Matrix I I A) (h : Fix D g) :
    ∃ f : RingOf D →ₐ[K] A, (universal D).map f = g := by
  let L := assignment (K:=K) g
  have he : relations D ≤ RingHom.ker L := by
    apply Ideal.span_le.mpr
    intro p hp
    apply RingHom.mem_ker.mpr
    apply (satisfies D L).mp _ p hp
    rw [show generic.map L = g from generic_assignment g]
    exact h
  let f := Ideal.Quotient.liftₐ (relations D) L (fun a ha => RingHom.mem_ker.mp (he ha))
  refine ⟨f,?_⟩
  have e : (universal D).map f = generic.map L := by
    ext i j
    rfl
  rw [e,generic_assignment]

variable {n : ℕ} (v : Tensor K I n)

def Pointwise : Prop :=
  ∀ g : Matrix I I K, Fix D g → power g n *ᵥ v = v

theorem point_nil [IsAlgClosed K] (h : Pointwise D v) (i : Word I n) :
    IsNilpotent (displacement (power (universal D) n) v i) := by
  have he : defect v i ∈ (relations D).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=K),mem_vanishingIdeal_iff]
    intro x hx
    rw [relations,zeroLocus_span] at hx
    have hg := (satisfies D (aeval x)).mpr hx
    have e : base K v = v := by
      ext j
      exact Algebra.algebraMap_self_apply (v j)
    rw [defect_map,displacement,e,h _ hg,sub_self]
    rfl
  obtain ⟨m,hm⟩ := he
  refine ⟨m,?_⟩
  rw [universal,← defect_map,← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hm

end Nilsson.Recognition

