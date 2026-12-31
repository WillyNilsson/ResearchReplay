module

public import Nilsson.RecognitionGenerated

/-! The inverse form in two slots forces preservation of the
contracting form, including after any field extension. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I] [DecidableEq I] {m n : ℕ}

variable (D : Family K I) (G : Matrix I I K)
variable (E : Type*) [Field E] [Algebra K E]
local notation "H" => G.map (algebraMap K E)

def Coform : Prop := ∃ c ∈ D 2, unpack c * G = 1

theorem Coform.perfect (hc : Coform D G) : Perfect D := by
  obtain ⟨c,hc,he⟩ := hc
  exact ⟨c,hc,G,he⟩

theorem adjugate (c g h : Matrix I I E) (he : c*h = 1) (hg : g*c*gᵀ = c) :
    gᵀ*h*g = h := by
  have e : g * (c*gᵀ*h) = 1 := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hg,he]
  have e' : c * (gᵀ*h*g) = 1 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_eq_one_comm.mp e]
  have e'' := congrArg (fun M => h*M) e'
  simpa only [← Matrix.mul_assoc,mul_eq_one_comm.mp he,one_mul,mul_one] using e''

theorem Coform.isometry (hc : Coform D G) (g : Matrix I I E) (hg : Fix D g) :
    gᵀ * H * g = H := by
  obtain ⟨c,hc,he⟩ := hc
  apply adjugate E ((unpack c).map (algebraMap K E)) g H _ (congruence g c (hg 2 c hc))
  rw [← Matrix.map_mul,he,Matrix.map_one _ (map_zero _) (map_one _)]

end Nilsson.Recognition

