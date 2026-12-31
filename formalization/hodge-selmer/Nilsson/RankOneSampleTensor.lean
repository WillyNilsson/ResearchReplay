module

public import Nilsson.RankOneSampleFrame

/-! Walsh tests for functionals expressible as a sum of at most d pure tensors.
Such tests are stable under transpose and detect the distribution on every d-frame. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Binary
open Module LinearMap Finset AllRanks Frames
open scoped Classical

variable {V W Ω : Type*}
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup W] [Module F W] [Finite W] [Fintype Ω]

def tensorValue {d : ℕ} (x : Fin d → V) (l : Fin d → Dual F W) (g : V →ₗ[F] W) : F :=
  ∑ j, l j (g (x j))

def LowRank (f : Ω → (V →ₗ[F] W)) (w : Ω → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ x : Fin d → V, ∀ l : Fin d → Dual F W, (∃ g, tensorValue x l g ≠ 0) →
    |∑ a, w a * sign (tensorValue x l (f a))| ≤ ε

variable (f : Ω → (V →ₗ[F] W)) (w : Ω → ℝ) (d : ℕ) (ε : ℝ)

theorem lowRank_dual (h : LowRank f w d ε) :
    LowRank (fun a => (f a).dualMap) w d ε := by
  intro l t hn
  let x (j : Fin d) := (evalEquiv F V).symm (t j)
  have he (g : V →ₗ[F] W) : tensorValue x l g = tensorValue l t g.dualMap := by
    apply sum_congr rfl
    intro j _
    exact apply_evalEquiv_symm_apply F V (g.dualMap (l j)) (t j)
  simp_rw [← he]
  apply h
  obtain ⟨r,hr⟩ := hn
  let g := (evalEquiv F W).symm.toLinearMap.comp (r.dualMap.comp (evalEquiv F V).toLinearMap)
  have hg : g.dualMap = r := by
    ext u v
    exact apply_evalEquiv_symm_apply F W u (r.dualMap (evalEquiv F V v))
  exact ⟨g,by rw [he,hg]; exact hr⟩

omit [Finite W] [Finite V] in
theorem frame_tensor (i : Frame F V d) (t : Dual F ((Fin d → F) →ₗ[F] W)) :
    ∃ (x : Fin d → V) (l : Fin d → Dual F W),
      ∀ g : V →ₗ[F] W, tensorValue x l g = t (g.comp i.val) := by
  let b := Pi.basisFun F (Fin d)
  let col (j : Fin d) : W →ₗ[F] ((Fin d → F) →ₗ[F] W) :=
    { toFun := fun y => (b.coord j).smulRight y
      map_add' := fun a c => LinearMap.ext fun z => smul_add _ a c
      map_smul' := fun r a => LinearMap.ext fun z => smul_comm _ r a }
  refine ⟨fun j => i.val (b j),fun j => t.comp (col j),fun g => ?_⟩
  have he : ∑ j, col j (g (i.val (b j))) = g.comp i.val := by
    apply b.ext
    intro j
    simp [LinearMap.sum_apply,col,Basis.coord_apply,Finsupp.single_apply,ite_smul]
  rw [← he,map_sum]
  rfl

omit [Finite W] [Finite V] in
theorem lowRank_frame (h : LowRank f w d ε) (i : Frame F V d)
    (t : Dual F ((Fin d → F) →ₗ[F] W)) (ht : t ≠ 0) :
    |∑ a, w a * sign (t ((f a).comp i.val))| ≤ ε := by
  obtain ⟨x,l,he⟩ := frame_tensor d i t
  simp_rw [← he]
  apply h
  obtain ⟨z,hz⟩ := surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self F) ht 1
  obtain ⟨r,hr⟩ := i.val.exists_leftInverse_of_injective (ker_eq_bot.mpr i.property)
  exact ⟨z.comp r,by rw [he,comp_assoc,hr,comp_id,hz]; exact one_ne_zero⟩

end Nilsson.Sampling.Binary
end
