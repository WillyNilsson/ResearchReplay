module

public import Nilsson.RecognitionMoments
public import Nilsson.RecognitionUniversal

/-! Any symmetric moment system compatible with tensor insertion and
normalized in degree zero recovers all pointwise fixed vectors. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix MvPolynomial

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I]
variable (D : Family K I)
variable (P : System K I) (hs : Symmetric P)

def ann : Ideal (Poly K I) where
  carrier := {p | ∀ q : Poly K I, average P hs (q*p) = 0}
  zero_mem' := by intro q; rw [mul_zero,map_zero]
  add_mem' := by
    intro x y hx hy q
    rw [mul_add,map_add,hx q,hy q,add_zero]
  smul_mem' := by
    intro x y hy q
    rw [smul_eq_mul,← mul_assoc,hy]

theorem avg_vanish (hp : Inserts D P) (p : Poly K I) (he : p ∈ relations D) :
    average P hs p = 0 := by
  have hh : relations D ≤ ann P hs :=
    Ideal.span_le.mpr (fun f hf => avg_relation D P hs hp f hf)
  have he' : ∀ q : Poly K I, average P hs (q*p) = 0 := hh he
  simpa only [one_mul] using he' 1

def Normalized : Prop := ∀ i j : Word I 0, P 0 i j = 1

theorem avg_one (h : Normalized P) : average P hs 1 = 1 := by
  have e : power (generic (K:=K) (I:=I)) 0 Fin.elim0 Fin.elim0 = 1 := by
    rw [power_apply,Finset.prod_of_isEmpty]
  rw [← e,average_entry,h]

theorem avg_defect (h : Normalized P) {n : ℕ} (v : Tensor K I n) (i : Word I n) :
    average P hs (defect v i) = (P n *ᵥ v) i - v i := by
  rw [defect_sum,map_sub,map_sum,← one_mul (algebraMap K (Poly K I) (v i)),avg_scalar,avg_one P hs h,one_mul]
  simp only [avg_scalar,average_entry]
  rfl

variable [CharZero K] [IsAlgClosed K] [DecidableEq I]

include hs in
theorem recover (hc : Perfect D) (hp : Inserts D P) (h : Normalized P)
    {n : ℕ} (v : Tensor K I n) (hv : Pointwise D v) : P n *ᵥ v = v := by
  ext i
  apply sub_eq_zero.mp
  rw [← avg_defect P hs h]
  exact avg_vanish D P hs hp _ (equations_exact D v hc hv i)

end Nilsson.Recognition

