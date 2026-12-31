module

public import Nilsson.RecognitionDisplacement
public import Nilsson.RecognitionPower

/-! Common stabilizers of any collection of tensors over arbitrary
commutative algebras. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I]

abbrev Family (K I : Type*) := ∀ n : ℕ, Set (Tensor K I n)

variable (D : Family K I) (g : Matrix I I A)

def Fix : Prop := ∀ n, ∀ v ∈ D n, power g n *ᵥ base A v = base A v

theorem fix_iff : Fix D g ↔ ∀ n, ∀ v ∈ D n, ∀ i, displacement (power g n) v i = 0 := by
  constructor
  · intro h n v hv
    rw [displacement,h n v hv,sub_self]
    exact fun _ => rfl
  · intro h n v hv
    exact sub_eq_zero.mp (funext (h n v hv))

theorem fix_base (g : Matrix I I K) :
    Fix D g ↔ ∀ n, ∀ v ∈ D n, power g n *ᵥ v = v := by
  have he {n : ℕ} (v : Tensor K I n) : base K v = v := by
    ext i
    exact Algebra.algebraMap_self_apply (v i)
  simp only [Fix,he]

theorem Fix.extend (h : Fix D g) (f : A →ₐ[K] B) : Fix D (g.map f) := by
  apply (fix_iff D _).mpr
  intro n v hv i
  rw [power_alg,← displacement_map,Function.comp_apply,(fix_iff D g).mp h n v hv i,map_zero]

theorem Fix.mul (a : Matrix I I A) (hg : Fix D g) (ha : Fix D a) : Fix D (g*a) := by
  intro n v hv
  rw [power_mul,← mulVec_mulVec,ha n v hv,hg n v hv]

theorem Fix.inverse [DecidableEq I] (a : Matrix I I A) (h : a*g = 1) (hg : Fix D g) :
    Fix D a := by
  intro n v hv
  calc
    _ = power a n *ᵥ power g n *ᵥ base A v := by rw [hg n v hv]
    _ = _ := by rw [mulVec_mulVec,← power_mul,h,power_one,one_mulVec]

end Nilsson.Recognition

