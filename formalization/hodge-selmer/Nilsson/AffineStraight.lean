module

public import Nilsson.AffinePathCycles

/-!
Necessity for straight paths with arbitrary real starting points and
signed integral tangent weights. For sufficiency, the constructed paths
are developed short segments with nonzero length and weight.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

variable (A : L → AffineMap I s) (τ : Fin s → ℝ)

def straight (I : Type*) [Fintype I] : Submodule ℤ (Paths I) :=
  Submodule.span ℤ {p | ∃ (x y : Place I) (d : I → ℤ) (t : ℝ),
    (∀ i, y i = x i + (d i : ℝ) * t) ∧ p = arc x y d}

def ShortChain (p : Paths I) : Prop :=
  ∃ (T : Finset (Short I (Param s))) (c : Segments I s),
    (∀ e ∈ T, c e ≠ 0 ∧ evaluate τ e.stepLength ≠ 0) ∧
    p = ∑ e ∈ T, c e • arc (develop τ e.base) (develop τ e.target) e.vector

theorem short_straight {p : Paths I} (hp : ShortChain τ p) : p ∈ straight I := by
  obtain ⟨T,c,_,rfl⟩ := hp
  apply Submodule.sum_mem
  intro e _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨_,_,_,_,e.displacement τ,rfl⟩

theorem straight_graph (r : ℝ →ₗ[ℚ] Param s) {p : Paths I} (hp : p ∈ straight I) :
    graphLinear I s (shrinkChain r (ends I p)) = 0 := by
  unfold straight at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x,y,d,t,ht,rfl⟩ := hp
    rw [ends_arc,map_sub,shrink_label,shrink_label,shrink_boundary r x y d t ht]
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add,hp,hq,add_zero]
  | smul a p _ hp => simp only [map_zsmul,hp,smul_zero]

theorem straight_lift (hτ : LinearIndependent ℚ τ) {p : Paths I} {d : L → I → ℤ}
    (hp : p ∈ straight I) (hd : Represents A τ d p) : Liftable A d := by
  obtain ⟨Y,hy,he⟩ := hd
  obtain ⟨r,hr⟩ := retract_exists τ hτ
  refine ⟨fun l => graphLinear I s (shrinkChain r (Y l)),?_,fun l i => ?_⟩
  · have h := straight_graph r hp
    rwa [he,shrink_demand A hr,graph_demand,neg_eq_zero] at h
  rw [projection_linear,shrink_mass,hy]

theorem short_of_lift (hτ : LinearIndependent ℚ τ) {d : L → I → ℤ} (h : Liftable A d) :
    ∃ p : Paths I, ShortChain τ p ∧ Represents A τ d p := by
  obtain ⟨Y,c,T,hy,ht,he⟩ := nondegenerate_segments τ hτ h
  refine ⟨_,⟨T,c,fun e hm => ⟨(ht e hm).1,(ht e hm).2.1⟩,rfl⟩,
    fun l => developChain τ (Y l),by simp [develop_mass,hy],?_⟩
  rw [← develop_demand]
  rw [add_eq_zero_iff_eq_neg,← Finset.sum_neg_distrib] at he
  simp only [neg_sub] at he
  rw [demand,← he]
  simp only [map_sum,map_zsmul,ends_arc,map_sub,← label_point,develop_label]

theorem path_criterion (hτ : LinearIndependent ℚ τ) (d : L → I → ℤ) :
    Liftable A d ↔ ∃ p : Paths I, ShortChain τ p ∧ Represents A τ d p :=
  ⟨short_of_lift A τ hτ,fun ⟨_,hp,hd⟩ => straight_lift A τ hτ (short_straight τ hp) hd⟩

theorem path_criterion_general (hτ : LinearIndependent ℚ τ) (d : L → I → ℤ) :
    Liftable A d ↔ ∃ p : Paths I, p ∈ straight I ∧ Represents A τ d p := by
  constructor
  · intro h
    obtain ⟨p,hp,hd⟩ := short_of_lift A τ hτ h
    exact ⟨p,short_straight τ hp,hd⟩
  exact fun ⟨_,hp,hd⟩ => straight_lift A τ hτ hp hd

end Nilsson.Affine.Edge
