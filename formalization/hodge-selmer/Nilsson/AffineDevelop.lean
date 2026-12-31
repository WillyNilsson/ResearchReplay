module

public import Nilsson.AffineBalance

/-!
Develop the signed short segments into real coordinates. For independent
periods the position map is injective, and zero-length segments may all
be omitted. The endpoint equation is an equality in the free group of
integral tangent-valued vertices before projection to the manifold.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

def evaluate (τ : Fin s → ℝ) (a : Param s) := ∑ t, (a t : ℝ) * τ t

def develop (τ : Fin s → ℝ) (P : Point I s) := fun i => evaluate τ (P i)

theorem evaluate_zero (τ : Fin s → ℝ) (hτ : LinearIndependent ℚ τ) (a : Param s) :
    evaluate τ a = 0 ↔ a = 0 := by
  constructor
  · intro h
    exact funext ((Fintype.linearIndependent_iff.mp hτ) a (by
      simpa only [Rat.smul_def,evaluate] using h))
  rintro rfl
  simp [evaluate]

omit [DecidableEq I] [Fintype I] in
theorem develop_inj (τ : Fin s → ℝ) (hτ : LinearIndependent ℚ τ) :
    Function.Injective (develop (I := I) τ) := by
  intro P Q e
  funext i
  apply sub_eq_zero.mp
  rw [← evaluate_zero τ hτ]
  have hi := congrFun e i
  change evaluate τ (P i) = evaluate τ (Q i) at hi
  simp only [evaluate,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hi

omit [DecidableEq I] in
theorem AffineMap.develop_point (A : AffineMap I s) (τ : Fin s → ℝ) (P : Point I s)
    (i : I) : develop τ (A.point P) i =
      (∑ j, (A.matrix i j : ℝ) * develop τ P j) + develop τ A.shift i := by
  simp only [develop,evaluate,AffineMap.point,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_intCast,add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

namespace Short

def base : Short I (Param s) → Point I s
  | .axis p _ _ | .pair p _ _ _ _ => p

def stepLength : Short I (Param s) → Param s
  | .axis _ a _ | .pair _ a _ _ _ => a

def vector : Short I (Param s) → I → ℤ
  | .axis _ _ i => Pi.single i 1
  | .pair _ _ i j _ => Pi.single i 1 + Pi.single j 1

def target (e : Short I (Param s)) : Point I s :=
  e.base + fun i => e.vector i • e.stepLength

omit [Fintype I] in
theorem displacement (e : Short I (Param s)) (τ : Fin s → ℝ) (i : I) :
    develop τ e.target i =
      develop τ e.base i + (e.vector i : ℝ) * evaluate τ e.stepLength := by
  simp only [develop,target,evaluate,Pi.add_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul,
    Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc]

omit [Fintype I] in
theorem primitive (e : Short I (Param s)) : ∃ i, e.vector i = 1 := by
  cases e with
  | axis p a i => exact ⟨i,by simp [vector]⟩
  | pair p a i j h => exact ⟨i,by simp [vector,h]⟩

theorem boundary (e : Short I (Param s)) :
    shortBoundary (basisVertex I (Param s)) e =
      tangentVertex e.target e.vector - tangentVertex e.base e.vector := by
  cases e with
  | axis p a i =>
    simp only [shortBoundary,target,base,stepLength,vector,offset_single,tangentVertex,symbol_single]
  | pair p a i j h =>
    have he : (fun k => ((Pi.single i 1 + Pi.single j 1 : I → ℤ) k) • a) =
        unit i a + unit j a := by
      funext k
      rw [Pi.add_apply,add_smul,← offset_single,← offset_single]
      rfl
    simp only [shortBoundary,target,base,stepLength,vector,tangentVertex]
    rw [he,symbol_add,symbol_add,symbol_single,symbol_single,symbol_single,symbol_single]

theorem degenerate (e : Short I (Param s)) (h : e.stepLength = 0) :
    shortBoundary (basisVertex I (Param s)) e = 0 := by
  have he : e.target = e.base := by funext i; simp [target,h]
  rw [boundary,he,sub_self]

end Short

theorem nondegenerate_segments {A : L → AffineMap I s} {d : L → I → ℤ}
    (τ : Fin s → ℝ) (hτ : LinearIndependent ℚ τ) (h : Liftable A d) :
    ∃ (Y : L → Formal I s) (c : Segments I s) (T : Finset (Short I (Param s))),
      (∀ l, mass I s (Y l) = d l) ∧
      (∀ e ∈ T, c e ≠ 0 ∧ evaluate τ e.stepLength ≠ 0 ∧
        ∀ i, develop τ e.target i =
          develop τ e.base i + (e.vector i : ℝ) * evaluate τ e.stepLength) ∧
      (∑ e ∈ T, c e • (tangentVertex e.target e.vector - tangentVertex e.base e.vector)) +
      (∑ l, ((A l).transport (Y l) - Y l)) = 0 := by
  classical
  obtain ⟨Y,c,hm,hc⟩ := realize_lift h
  let T := c.support.filter fun e => e.stepLength ≠ 0
  refine ⟨Y,c,T,hm,?_,?_⟩
  · intro e he
    obtain ⟨he,hz⟩ := Finset.mem_filter.mp he
    exact ⟨Finsupp.mem_support_iff.mp he,mt (evaluate_zero τ hτ _).mp hz,e.displacement τ⟩
  simp only [← Short.boundary]
  rw [add_eq_zero_iff_eq_neg,← Finset.sum_neg_distrib]
  simp only [neg_sub]
  change _ = demand A Y
  rw [← hc,segmentBoundary,Finsupp.linearCombination_apply,
    Finsupp.sum]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hne
  have hz : e.stepLength = 0 := Classical.byContradiction fun h' => hne (Finset.mem_filter.mpr ⟨he,h'⟩)
  rw [e.degenerate hz,smul_zero]

end Nilsson.Affine.Edge
