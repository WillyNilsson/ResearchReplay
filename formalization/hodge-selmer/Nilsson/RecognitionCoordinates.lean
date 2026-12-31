module

public import Nilsson.RecognitionFix
public import Mathlib.RingTheory.Nullstellensatz

/-! The coordinate ring defined by the tensor equations themselves,
with no radical taken. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix MvPolynomial

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I]
variable (D : Family K I)

abbrev Poly (K I : Type*) [Field K] := MvPolynomial (I × I) K

def generic : Matrix I I (Poly K I) := Matrix.of fun i j => X (i,j)

def defect {n : ℕ} (v : Tensor K I n) (i : Word I n) : Poly K I :=
  displacement (power generic n) v i

def equations : Set (Poly K I) := {p | ∃ n, ∃ v ∈ D n, ∃ i, p = defect v i}

def relations : Ideal (Poly K I) := Ideal.span (equations D)

abbrev RingOf := Poly K I ⧸ relations D

def mk : Poly K I →ₐ[K] RingOf D := Ideal.Quotient.mkₐ K (relations D)

def universal : Matrix I I (RingOf D) := generic.map (mk D)

theorem defect_map {n : ℕ} (v : Tensor K I n) (i : Word I n) (f : Poly K I →ₐ[K] A) :
    f (defect v i) = displacement (power (generic.map f) n) v i := by
  rw [power_alg,← displacement_map]
  rfl

theorem satisfies (f : Poly K I →ₐ[K] A) :
    Fix D (generic.map f) ↔ ∀ p ∈ equations D, f p = 0 := by
  rw [fix_iff]
  constructor
  · rintro h p ⟨n,v,hv,i,rfl⟩
    rw [defect_map,h n v hv i]
  · intro h n v hv i
    rw [← defect_map]
    exact h _ ⟨n,v,hv,i,rfl⟩

theorem universal_fix : Fix D (universal D) := by
  apply (satisfies D (mk D)).mpr
  intro p hp
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)

def assignment (g : Matrix I I A) : Poly K I →ₐ[K] A :=
  aeval (fun t => g t.1 t.2)

omit [Fintype I] in
theorem generic_assignment (g : Matrix I I A) :
    generic.map (assignment (K:=K) g) = g := by
  ext i j
  simp only [generic,Matrix.map_apply,Matrix.of_apply,assignment,aeval_X]

end Nilsson.Recognition

