module

public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Rational approximation in a linear system with positivity

Use one rational-linear functional on the real coefficient field.
This commutes with every rational constraint simultaneously. Positive
definiteness is open by compactness of the real unit sphere.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Module Finset
open scoped Classical

variable {J : Type*}

theorem approximate (x : J → ℝ) (U : Set (J → ℝ)) (hu : IsOpen U) (hx : x ∈ U) :
    ∃ l : ℝ →ₗ[ℚ] ℚ, (fun j => (l (x j) : ℝ)) ∈ U := by
  let ι := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Basis ι ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let φ (g : ι → ℝ) (j : J) : ℝ := b.constr ℚ g (x j)
  have hc : Continuous φ := by
    refine continuous_pi fun j => ?_
    simp only [φ,Basis.constr_apply,Finsupp.sum]
    exact continuous_finsetSum _ (fun i _ => by
      simp only [Rat.smul_def]
      exact continuous_const.mul (continuous_apply i))
  have he : φ b = x := by
    have hh : b.constr ℚ b = LinearMap.id := b.constr_eq ℚ (by intro i; rfl)
    exact funext fun j => LinearMap.congr_fun hh (x j)
  have hd : DenseRange (fun g : ι → ℚ => fun i => (g i : ℝ)) :=
    DenseRange.piMap (Y := fun _ : ι => ℝ) (X := fun _ => ℚ) (f := fun _ => Rat.cast)
      (fun _ => Rat.denseRange_cast)
  obtain ⟨g,hg⟩ := hd.exists_mem_open (hu.preimage hc) ⟨b,show φ b ∈ U by rwa [he]⟩
  refine ⟨b.constr ℚ g,?_⟩
  have hh : (fun j => (b.constr ℚ g (x j) : ℝ)) = φ (fun i => (g i : ℝ)) := by
    funext j
    simp [φ,Basis.constr_apply,Finsupp.sum,Rat.smul_def]
  rw [hh]
  exact hg

/-- Rationalize a positive real point of any homogeneous rational
linear system while preserving strict positivity on all nonzero
real vectors. -/
theorem approximate_positive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (x : J → ℝ)
    (Q : (J → ℝ) → E → ℝ) (continuous : Continuous (Function.uncurry Q))
    (homogeneous : ∀ y t v, Q y (t • v) = (t:ℝ)^2 * Q y v)
    (positive : ∀ v, v ≠ 0 → 0 < Q x v) :
    ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ v, v ≠ 0 → 0 < Q (fun j => (l (x j):ℝ)) v := by
  have ho : IsOpen {p : (J → ℝ) × E | 0 < Q p.1 p.2} := isOpen_lt continuous_const continuous
  have hs : ({x} : Set (J → ℝ)) ×ˢ Metric.sphere (0:E) 1 ⊆
      {p : (J → ℝ) × E | 0 < Q p.1 p.2} := by
    rintro ⟨y,v⟩ ⟨he,hv⟩
    change y = x at he
    subst y
    apply positive
    intro hz
    change v = 0 at hz
    simp [hz] at hv
  obtain ⟨U,V,hu,_,hx,hv,he⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) ho hs
  obtain ⟨l,hl⟩ := approximate x U hu (hx rfl)
  refine ⟨l,?_⟩
  · intro v hn
    have hn' : ‖v‖⁻¹ • v ∈ Metric.sphere (0:E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      simpa using (norm_smul_inv_norm (𝕜 := ℝ) hn)
    have hq : 0 < Q (fun j => (l (x j):ℝ)) (‖v‖⁻¹ • v) := @he ((fun j => (l (x j):ℝ)),‖v‖⁻¹ • v) ⟨hl,hv hn'⟩
    rw [homogeneous] at hq
    exact pos_of_mul_pos_right hq (sq_nonneg _)

/-- Rationalize a positive real point of any homogeneous rational
linear system while preserving strict positivity on all nonzero
real vectors. -/
theorem rationalize {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Fintype J] (a : R → J → ℚ) (x : J → ℝ)
    (solution : ∀ i, ∑ j, (a i j : ℝ) * x j = 0)
    (Q : (J → ℝ) → E → ℝ) (continuous : Continuous (Function.uncurry Q))
    (homogeneous : ∀ y t v, Q y (t • v) = (t:ℝ)^2 * Q y v)
    (positive : ∀ v, v ≠ 0 → 0 < Q x v) :
    ∃ y : J → ℚ, (∀ i, ∑ j, a i j * y j = 0) ∧
      ∀ v, v ≠ 0 → 0 < Q (fun j => (y j:ℝ)) v := by
  obtain ⟨l,hl⟩ := approximate_positive x Q continuous homogeneous positive
  refine ⟨fun j => l (x j),?_,hl⟩
  · intro i
    have h := congrArg l (solution i)
    simp only [map_sum,map_zero] at h
    simpa [← Rat.smul_def] using h

end Nilsson.FourMain

#print axioms Nilsson.FourMain.approximate
#print axioms Nilsson.FourMain.rationalize
