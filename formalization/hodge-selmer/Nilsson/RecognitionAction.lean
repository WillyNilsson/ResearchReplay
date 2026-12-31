module

public import Nilsson.RecognitionAdjunction

/-! Equivariance of coordinate permutations and tensor product. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I] [DecidableEq I] {m n : ℕ}

omit [DecidableEq I] in
theorem act_perm (g : Matrix I I K) (e : Equiv.Perm (Fin n)) (x : Tensor K I n) :
    power g n *ᵥ perm e x = perm e (power g n *ᵥ x) := by
  ext i
  simp only [perm,Matrix.mulVec_apply,Matrix.row_apply,dotProduct]
  conv_rhs => rw [← sum_perm e]
  simp only [power_perm]

omit [DecidableEq I] in
theorem act_join_eq (g : Matrix I I K) (x : Tensor K I m) (y : Tensor K I n) :
    power g (m+n) *ᵥ join x y = join (power g m *ᵥ x) (power g n *ᵥ y) := by
  ext k
  obtain ⟨⟨i,a⟩,rfl⟩ := (Fin.appendEquiv m n).surjective k
  change (power g (m+n) *ᵥ join x y) (Fin.append i a) =
    join (power g m *ᵥ x) (power g n *ᵥ y) (Fin.append i a)
  rw [act_join,join_apply]

omit [Fintype I] [DecidableEq I] in
theorem power_transpose (g : Matrix I I K) (n : ℕ) :
    power gᵀ n = (power g n)ᵀ := by
  ext i j
  rfl

omit [DecidableEq I] in
theorem act_unit (g : Matrix I I K) :
    power g 0 *ᵥ (1 : Tensor K I 0) = 1 := by
  ext i
  simp [Matrix.mulVec_apply,dotProduct,power_apply]

omit [DecidableEq I] in
theorem act_cap (g H : Matrix I I K) (x : Tensor K I (m+n)) (v : Tensor K I n) :
    cap H v (power g (m+n) *ᵥ x) =
    power g m *ᵥ (fun j => ∑ b, x (Fin.append j b) * ((power g n)ᵀ *ᵥ power H n *ᵥ v) b) := by
  ext i
  unfold cap
  generalize power H n *ᵥ v = z
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row_apply]
  simp only [sum_append (m:=m) (n:=n),entry_append,Finset.sum_mul,Finset.mul_sum,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro b _
  refine Finset.sum_congr rfl ?_
  intro a _
  simp only [mul_left_comm,mul_comm]

omit [DecidableEq I] in
theorem fix_cap (g H : Matrix I I K) (h : gᵀ * H * g = H)
    (x : Tensor K I (m+n)) (v : Tensor K I n)
    (hx : power g (m+n) *ᵥ x = x) (hv : power g n *ᵥ v = v) :
    power g m *ᵥ cap H v x = cap H v x := by
  have he : (power g n)ᵀ *ᵥ power H n *ᵥ v = power H n *ᵥ v := by
    have e := congrArg (fun M => power M n *ᵥ v) h
    simpa only [power_mul,power_transpose,← mulVec_mulVec,hv] using e
  have e := act_cap g H x v
  rw [hx,he] at e
  exact e.symm

end Nilsson.Recognition

