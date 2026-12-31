module

public import Nilsson.RecognitionTheorem

/-! Recognition on a specified factor of a product. The inclusion
may be any rectangular matrix. In particular it need not identify a
coordinate summand. -/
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
variable {J M : Type*} [Fintype J] [Fintype M]

def tensorMap (u : Matrix I J K) (n : ℕ) : Matrix (Word I n) (Word J n) K :=
  Matrix.of (fun i j => ∏ k, u (i k) (j k))

omit [DecidableEq I] [Fintype I] [Fintype M] in
theorem tensor_comp (u : Matrix I J K) (w : Matrix J M K) (n : ℕ) :
    tensorMap (u*w) n = tensorMap u n * tensorMap w n := by
  ext i j
  simp only [tensorMap,Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (fun k a => u (i k) a * w a (j k))]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

omit [DecidableEq I] in
theorem factor_fixed (u : Matrix I J K) (v : Tensor K J n)
    (g : Matrix I I E) (a : Matrix J J E)
    (he : g * u.map (algebraMap K E) = u.map (algebraMap K E) * a)
    (ha : power a n *ᵥ base E v = base E v) :
    power g n *ᵥ base E (tensorMap u n *ᵥ v) = base E (tensorMap u n *ᵥ v) := by
  let t := u.map (algebraMap K E)
  have e : base E (tensorMap u n *ᵥ v) = tensorMap t n *ᵥ base E v := by
    ext i
    simp only [base,Function.comp_apply,RingHom.map_mulVec]
    have hm : (tensorMap u n).map (algebraMap K E) = tensorMap t n := by
      ext k j
      simp only [tensorMap,Matrix.of_apply,Matrix.map_apply,map_prod,t]
    rw [hm]
  rw [e,mulVec_mulVec]
  have hc : power g n * tensorMap t n = tensorMap t n * power a n :=
    (tensor_comp g t n).symm.trans ((congrArg (fun x => tensorMap x n) he).trans (tensor_comp t a n))
  rw [hc,← mulVec_mulVec,ha]

variable [LinearOrder E] [IsStrictOrderedRing E]
    (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] [CharZero K]

theorem factor_recognition {Γ : Type*} (ρ : Γ → Matrix J J L) (u : Matrix I J K)
    (hc : Coform D G) (hp : Metric D G E)
    (himage : ∀ g : Matrix I I L, Fix D g →
      ∃ a : Γ, g * u.map (algebraMap K L) = u.map (algebraMap K L) * ρ a)
    (v : Tensor K J n) (hv : ∀ a, power (ρ a) n *ᵥ base L v = base L v) :
    Expression D G (tensorMap u n *ᵥ v) := by
  apply (tensor_recognition D G E L hc hp _).mp
  intro g hg
  obtain ⟨a,ha⟩ := himage g hg
  exact factor_fixed L u v g (ρ a) ha (hv a)

end Nilsson.Recognition

