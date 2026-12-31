module

public import Nilsson.EffectiveEmbedding

/-! # The finite direct sum in Proposition ef -/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

variable {K S I : Type*} [Field K]
    {U : Type*} [AddCommGroup U] [Module K U]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

def pointwise (α : ∀ i, S → V i →ₗ[K] V i) (s : S) :
    (∀ i, V i) →ₗ[K] (∀ i, V i) :=
  LinearMap.pi fun i => (α i s).comp (LinearMap.proj i)

/-- A family of split inclusions gives a split inclusion into the
product. For finite I this is the direct sum in Proposition ef. -/
def Summand.all {α : ∀ i, S → V i →ₗ[K] V i} {β : ∀ i, S → W i →ₗ[K] W i}
    (f : ∀ i, Summand (α i) (β i)) : Summand (pointwise α) (pointwise β) where
  incl := LinearMap.pi fun i => (f i).incl.comp (LinearMap.proj i)
  proj := LinearMap.pi fun i => (f i).proj.comp (LinearMap.proj i)
  incl_map := by
    intro s
    apply LinearMap.ext
    intro v
    funext i
    exact (f i).incl_map.apply s (v i)
  proj_map := by
    intro s
    apply LinearMap.ext
    intro w
    funext i
    exact (f i).proj_map.apply s (w i)
  splits := by
    intro v
    funext i
    exact (f i).splits (v i)

theorem direct_sum {σ : S → U →ₗ[K] U} {α : ∀ i, S → V i →ₗ[K] V i}
    {β : ∀ i, S → W i →ₗ[K] W i}
    (e : U ≃ₗ[K] (∀ i, V i)) (he : Equivariant σ (pointwise α) e.toLinearMap)
    (simple : ∀ i, Nonempty (Summand (α i) (β i))) :
    Nonempty (Summand σ (pointwise β)) := by
  have inv : Equivariant (pointwise α) σ e.symm.toLinearMap := by
    intro s
    apply LinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := e.surjective v
    change e.symm (pointwise α s (e u)) = σ s (e.symm (e u))
    have h : e (σ s u) = pointwise α s (e u) := he.apply s u
    rw [← h,e.symm_apply_apply,e.symm_apply_apply]
  let D : Summand σ (pointwise α) :=
    ⟨e.toLinearMap,e.symm.toLinearMap,he,inv,e.symm_apply_apply⟩
  exact ⟨D.trans (Summand.all (fun i => (simple i).some))⟩

end Nilsson.Effective

#print axioms Nilsson.Effective.direct_sum
