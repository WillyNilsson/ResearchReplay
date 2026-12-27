import Kalton.Restriction

/-!
# Enlarging finite rank projections

A projection can be enlarged to fix any given finite list of vectors and
to preserve any given functional. A finite net in its range also lets us
lift its values with a loss of at most two at the next stage.
-/
noncomputable section
open Set Filter Topology Metric TopologicalSpace

namespace Kalton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Range of a bounded endomorphism, with its usual linear structure. -/
abbrev imL (P : E →L[ℝ] E) := LinearMap.range P.toLinearMap

structure SmallProj (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  op : E →L[ℝ] E
  twice : ∀ x, op (op x) = op x
  small : FiniteDimensional ℝ (imL op)

namespace SmallProj

instance : Inhabited (SmallProj E) :=
  ⟨⟨0, fun x ↦ by simp, by
    apply Submodule.finiteDimensional_of_le (S₂ := (⊥ : Submodule ℝ E))
    rintro _ ⟨x,rfl⟩
    exact Submodule.zero_mem _⟩⟩

instance : LE (SmallProj E) where
  le P Q := (∀ x, P.op (Q.op x) = P.op x) ∧ (∀ x, Q.op (P.op x) = P.op x)

instance : Preorder (SmallProj E) where
  le_refl P := ⟨P.twice, P.twice⟩
  le_trans P Q R h k := by
    constructor
    · intro x
      exact calc P.op (R.op x)
            _ = P.op (Q.op (R.op x)) := (h.1 _).symm
            _ = P.op x := by rw [k.1, h.1]
    · intro x
      exact calc R.op (P.op x)
            _ = R.op (Q.op (P.op x)) := by rw [h.2]
            _ = P.op x := by rw [k.2, h.2]

theorem fixed {P Q : SmallProj E} (h : P ≤ Q) {x : E} (hx : P.op x = x) :
    Q.op x = x := by simpa only [hx] using h.2 x

theorem enlarge (P : SmallProj E) (x : E) (f : StrongDual ℝ E)
    (h : f (x - P.op x) ≠ 0) :
    ∃ Q : SmallProj E, P ≤ Q ∧ Q.op x = x ∧ ∀ z, f (Q.op z) = f z := by
  let v := x - P.op x
  have hv : f v ≠ 0 := h
  have hp : P.op v = 0 := by simp [v, P.twice]
  let g : StrongDual ℝ E := (f v)⁻¹ • (f - f.comp P.op)
  have hg (z : E) : g z = (f v)⁻¹ * f (z - P.op z) := by
    simp [g, smul_eq_mul]
  have hg1 : g v = 1 := by rw [hg, hp, sub_zero, inv_mul_cancel₀ hv]
  have hg0 (z : E) : g (P.op z) = 0 := by simp [hg, P.twice]
  let q := P.op + g.smulRight v
  have hq (z : E) : q z = P.op z + (g z) • v := rfl
  have hleft (z : E) : P.op (q z) = P.op z := by rw [hq, map_add, P.twice, map_smul, hp]; simp
  have hright (z : E) : q (P.op z) = P.op z := by simp [hq, P.twice, hg0]
  have hid (z : E) : q (q z) = q z := by
    rw [hq (q z), hleft, hq z, map_add, map_smul, hg0, hg1, smul_eq_mul, mul_one, zero_add]
  have hsmall : FiniteDimensional ℝ (imL q) := by
    letI := P.small
    apply Submodule.finiteDimensional_of_le (S₂ := imL P.op ⊔ Submodule.span ℝ ({v} : Set E))
    rintro _ ⟨z,rfl⟩
    change q z ∈ _
    rw [hq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨z,rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton v))))
  refine ⟨⟨q,hid,hsmall⟩, ⟨hleft,hright⟩, ?_, ?_⟩
  · change q x = x
    have hgx : g x = 1 := by rw [hg]; exact inv_mul_cancel₀ hv
    rw [hq, hgx, one_smul]
    exact add_sub_cancel _ _
  · intro z
    change f (q z) = f z
    rw [hq, map_add, map_smul, smul_eq_mul, hg, mul_comm (f v)⁻¹, mul_assoc,
      inv_mul_cancel₀ hv, mul_one, map_sub, add_sub_cancel]

theorem add_vector (P : SmallProj E) (x : E) :
    ∃ Q : SmallProj E, P ≤ Q ∧ Q.op x = x := by
  by_cases h : P.op x = x
  · exact ⟨P,le_rfl,h⟩
  obtain ⟨f,hf⟩ := norming (x - P.op x)
  obtain ⟨Q,hq,hx,_⟩ := P.enlarge x (ev f)
    (hf.trans_ne (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h))))
  exact ⟨Q,hq,hx⟩

theorem add_test (P : SmallProj E) (f : StrongDual ℝ E) :
    ∃ Q : SmallProj E, P ≤ Q ∧ ∀ x, f (Q.op x) = f x := by
  by_cases h : ∀ x, f (P.op x) = f x
  · exact ⟨P,le_rfl,h⟩
  obtain ⟨x,hx⟩ := not_forall.mp h
  obtain ⟨Q,hq,_,hQ⟩ := P.enlarge x f (by rw [map_sub]; exact sub_ne_zero.mpr (Ne.symm hx))
  exact ⟨Q,hq,hQ⟩

theorem add_mem (P : SmallProj E) {s : Set E} (hs : s.Finite) :
    ∃ Q : SmallProj E, P ≤ Q ∧ ∀ x ∈ s, Q.op x = x := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨P,le_rfl,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨Q,hq,hQ⟩ := ih
    obtain ⟨R,hr,hR⟩ := Q.add_vector x
    refine ⟨R, hq.trans hr, ?_⟩
    rintro y (rfl | hy)
    · exact hR
    · exact fixed hr (hQ y hy)


/-- The extension is required to contain uniformly bounded preimages of
the values that the old projection takes on the unit ball. -/
def Lifts (P Q : SmallProj E) : Prop :=
  ∀ x : E, ∃ z, Q.op z = z ∧ P.op z = P.op x ∧ ‖z‖ ≤ 2 * ‖x‖

theorem finite_lifts (P : SmallProj E) :
    ∃ Q : SmallProj E, P ≤ Q ∧ Lifts P Q := by
  letI := P.small
  letI := FiniteDimensional.proper ℝ (imL P.op)
  let s := P.op.rangeRestrict '' closedBall (0 : E) 1
  have hs : s ⊆ closedBall (0 : imL P.op) ‖P.op‖ := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall, dist_zero_right]
    change ‖P.op x‖ ≤ ‖P.op‖
    rw [mem_closedBall, dist_zero_right] at hx
    exact (P.op.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  obtain ⟨t,ht,hfin,hts⟩ := Metric.finite_approx_of_totallyBounded
    ((isCompact_closedBall _ _).totallyBounded.subset hs) 1 zero_lt_one
  choose v hv he using fun y (hy : y ∈ t) ↦ ht hy
  let w : ↥t → E := fun y ↦ v y.val y.property
  haveI := hfin.to_subtype
  obtain ⟨Q,hq,hQ⟩ := P.add_mem (Set.finite_range w)
  have hu (x : E) (hx : ‖x‖ ≤ 1) :
      ∃ z, Q.op z = z ∧ P.op z = P.op x ∧ ‖z‖ ≤ 2 := by
    have hh := hts (mem_image_of_mem P.op.rangeRestrict
      (show x ∈ closedBall (0 : E) 1 by simpa))
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp hh
    let a := w ⟨y,hy⟩
    have ha : Q.op a = a := hQ _ ⟨⟨y,hy⟩,rfl⟩
    have hna : ‖a‖ ≤ 1 := by simpa using hv y hy
    have hne : ‖P.op x - P.op a‖ < 1 := by
      rw [mem_ball, ← he y hy, dist_eq_norm] at hyx
      exact hyx
    refine ⟨a + (P.op x - P.op a), ?_, ?_, ?_⟩
    · rw [map_add, ha, map_sub, hq.2, hq.2]
    · rw [map_add, map_sub, P.twice, P.twice, add_sub_cancel]
    · exact (norm_add_le _ _).trans (by linarith)
  refine ⟨Q,hq,fun x ↦ ?_⟩
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  have hn := norm_ne_zero_iff.mpr hx
  obtain ⟨z,hz,hp,htz⟩ := hu (‖x‖⁻¹ • x) (by
    simp [norm_smul,hn])
  refine ⟨‖x‖ • z, by rw [map_smul,hz], ?_, ?_⟩
  · rw [map_smul, hp, map_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
  · rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right htz (norm_nonneg _)

theorem step (P : SmallProj E) (x : E) (f : StrongDual ℝ E) :
    ∃ Q : SmallProj E, P ≤ Q ∧ Lifts P Q ∧ Q.op x = x ∧ ∀ z, f (Q.op z) = f z := by
  obtain ⟨Q,hq,hQ⟩ := P.finite_lifts
  obtain ⟨R,hr,hR⟩ := Q.add_vector x
  obtain ⟨S,hs,hS⟩ := R.add_test f
  refine ⟨S,hq.trans (hr.trans hs),fun z ↦ ?_,fixed hs hR,hS⟩
  obtain ⟨a,ha,ha'⟩ := hQ z
  exact ⟨a,fixed (hr.trans hs) ha,ha'⟩

end SmallProj

end Kalton
