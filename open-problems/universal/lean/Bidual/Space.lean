import Bidual.Tests

/-!
# The Banach space

Take the closure of the finite fields inside the bounded functions on all
tests. The norm is the supremum of the scalar evaluations, so comparison
tests enter with constant one.
-/
noncomputable section
open Finset Topology
namespace Bidual

abbrev Ambient := BoundedContinuousFunction Test ℝ

def finiteFields : Submodule ℝ Ambient where
  carrier := {z | ∃ (x : Field) (n : ℕ), Valid x ∧ Ends x n ∧ ∀ a, z a = read x a}
  zero_mem' := ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,fun a => (read_zero a).symm⟩
  add_mem' := by
    rintro z w ⟨x,n,hx,hxn,hzx⟩ ⟨y,m,hy,hym,hwy⟩
    refine ⟨x+y,max n m,hx.add hy,?_,?_⟩
    · intro p h
      simp [hxn p ((le_max_left _ _).trans_lt h),hym p ((le_max_right _ _).trans_lt h)]
    · intro a
      simp [hzx,hwy]
  smul_mem' := by
    rintro c z ⟨x,n,hx,hxn,hzx⟩
    refine ⟨c • x,n,hx.smul c,?_,?_⟩
    · intro p h
      simp [hxn p h]
    · intro a
      simp [hzx]

abbrev H := ↥(finiteFields.topologicalClosure)

instance (priority := high) hGroup : NormedAddCommGroup H :=
  Submodule.normedAddCommGroup _
instance (priority := high) hSpace : NormedSpace ℝ H :=
  Submodule.normedSpace _
instance completeH : CompleteSpace H :=
  finiteFields.isClosed_topologicalClosure.completeSpace_coe

abbrev Dual := StrongDual ℝ H
abbrev Second := StrongDual ℝ Dual

def coord (p : Site) : Dual :=
  (BoundedContinuousFunction.evalCLM ℝ (Test.point p)).comp finiteFields.topologicalClosure.subtypeL

def vals (z : H) : Field := fun p => coord p z

lemma coord_apply (p : Site) (z : H) : coord p z = z.val (.point p) := rfl
@[simp] lemma vals_add (z w : H) : vals (z+w) = vals z + vals w := by
  ext p; simp [vals]
@[simp] lemma vals_sub (z w : H) : vals (z-w) = vals z - vals w := by
  funext p; exact ContinuousLinearMap.map_sub _ _ _
@[simp] lemma vals_smul (c : ℝ) (z : H) : vals (c • z) = c • vals z := by
  ext p; simp [vals]
@[simp] lemma vals_zero : vals 0 = 0 := by
  ext p; simp [vals]

lemma of_finite_dense {s : Set H} (hc : IsClosed s)
    (h : ∀ z : H, z.val ∈ finiteFields → z ∈ s) (z : H) : z ∈ s := by
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp
    (show z.val ∈ closure (finiteFields : Set Ambient) from z.property) ε hε
  let v : H := ⟨w,finiteFields.le_topologicalClosure hw⟩
  exact ⟨v,h v hw,hd⟩

lemma finite_desc {z : H} (h : z.val ∈ finiteFields) :
    Valid (vals z) ∧ (∃ n, Ends (vals z) n) ∧ ∀ a, z.val a = read (vals z) a := by
  obtain ⟨x,n,hx,he,hz⟩ := h
  have hh : vals z = x := funext fun p => hz (.point p)
  rw [hh]
  exact ⟨hx,⟨n,he⟩,hz⟩

lemma vals_valid (z : H) : Valid (vals z) := by
  intro p h
  exact of_finite_dense (isClosed_eq (coord p).continuous
    (continuous_const (y := (0:ℝ)))) (fun _ hw => (finite_desc hw).1 _ h) z

lemma read_cont (a : Test) : Continuous fun z : H => read (vals z) a := by
  have hh (p : Site) : Continuous fun z => vals z p := (coord p).continuous
  cases a with
  | point p => exact hh _
  | pair p q _ _ => exact (hh _).sub (hh _)
  | pool S h c hc =>
    simp only [read,Jump.diff]
    exact (continuous_finset_sum _ (fun e _ =>
      continuous_const.mul (continuous_const.mul ((hh _).sub (hh _))))).div_const _

lemma value (z : H) (a : Test) : z.val a = read (vals z) a :=
  of_finite_dense (isClosed_eq
    (((BoundedContinuousFunction.evalCLM ℝ a).continuous).comp continuous_subtype_val)
    (read_cont a)) (fun _ hw => (finite_desc hw).2.2 a) z

lemma read_le (z : H) (a : Test) : |read (vals z) a| ≤ ‖z‖ := by
  rw [← value,← Real.norm_eq_abs]
  exact BoundedContinuousFunction.norm_coe_le_norm z.val _

lemma vals_bound (z : H) : Bound (vals z) ((64 * ‖z‖)^2) :=
  bound_of_read (read_le z)

lemma norm_le {z : H} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a, |read (vals z) a| ≤ r) : ‖z‖ ≤ r := by
  apply (BoundedContinuousFunction.norm_le hr (f := z.val)).mpr
  intro a
  rw [value,Real.norm_eq_abs]
  exact h a

lemma norm_bound {z : H} {u : ℝ} (h : Bound (vals z) u) : ‖z‖ ≤ 2 * Real.sqrt u :=
  norm_le (by positivity) (read_bound h (vals_valid z))

lemma norm_bound_sq {z : H} {u : ℝ} (h : Bound (vals z) u) : ‖z‖ ^ 2 ≤ 4 * u := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_bound h) 2).trans ?_
  rw [mul_pow,Real.sq_sqrt h.nonneg]
  norm_num

lemma vals_inj : Function.Injective vals := by
  intro x y he
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro a
  rw [value,value y,he]

def pack {x : Field} {u : ℝ} {n : ℕ} (hx : Valid x) (hb : Bound x u) (he : Ends x n) : H := by
  let z : Ambient := BoundedContinuousFunction.mkOfBound
    ⟨read x, continuous_of_discreteTopology⟩ (4 * Real.sqrt u) (by
      intro i j
      change dist (read x i) (read x j) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [read_bound hb hx i,read_bound hb hx j]))
  exact ⟨z,finiteFields.le_topologicalClosure ⟨x,n,hx,he,fun _ => rfl⟩⟩

@[simp] lemma vals_pack {x : Field} {u : ℝ} {n : ℕ}
    (hx : Valid x) (hb : Bound x u) (he : Ends x n) :
    vals (pack hx hb he) = x := rfl

end Bidual

