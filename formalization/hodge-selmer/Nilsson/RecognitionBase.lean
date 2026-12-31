module

public import Nilsson.RecognitionAction
public import Nilsson.RecognitionGenerated

/-! Compatibility with scalar extension and action on generated tensors. -/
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

omit [Fintype I] [DecidableEq I] in
theorem base_join (x : Tensor K I m) (v : Tensor K I n) :
    base E (join x v) = join (base E x) (base E v) := by
  ext i
  exact map_mul (algebraMap K E) _ _

omit [DecidableEq I] in
theorem base_cap (v : Tensor K I n) (x : Tensor K I (m+n)) :
    base E (cap G v x) = cap H (base E v) (base E x) := by
  ext i
  simp only [base,Function.comp_apply,cap,map_sum,map_mul,RingHom.map_mulVec,power_map]

omit [DecidableEq I] in
theorem fixed_expression (g : Matrix I I E) (hg : Fix D g) (ho : gᵀ * H * g = H)
    (x : Tensor K I n) (hx : Expression D G x) :
    power g n *ᵥ base E x = base E x := by
  induction hx with
  | unit =>
    have e : base E (1 : Tensor K I 0) = 1 := funext (fun _ => map_one _)
    rw [e,act_unit]
  | zero k =>
    have e : base E (0 : Tensor K I k) = 0 := funext (fun _ => map_zero _)
    rw [e,mulVec_zero]
  | @add k x y _ _ hx hy =>
    have e : base E (x+y) = base E x + base E y := funext (fun _ => map_add _ _ _)
    rw [e,mulVec_add,hx,hy]
  | @scale k c x _ hx =>
    have e : base E (c • x) = algebraMap K E c • base E x :=
      funext (fun i => map_mul (algebraMap K E) c (x i))
    rw [e,mulVec_smul,hx]
  | @shuffle k e x _ hx =>
    have he : base E (perm e x) = perm e (base E x) := rfl
    rw [he,act_perm,hx]
  | @insert k l x v _ hv hx =>
    rw [base_join,act_join_eq,hx,hg l v hv]
  | @contract k l x v _ hv hx =>
    rw [base_cap]
    exact fix_cap g H ho _ _ hx (hg l v hv)

end Nilsson.Recognition

