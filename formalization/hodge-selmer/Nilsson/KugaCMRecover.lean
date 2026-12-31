module

public import Nilsson.KugaCMBlock
public import Nilsson.KugaSkewFix

/-! No commutation with the skew operators has to be assumed for the
projector stabilizer. Stability of the separate factors in the proposed
orthogonal image is enough. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
variable (p q : End K T) (g : T ≃ₗ[K] T)

omit [FiniteDimensional K T] [CharZero K] in
theorem polar_inv (hg : ∀ t, Q (g t) = Q t) (x y : T) :
    Q.polarBilin (g x) y = Q.polarBilin x (g.symm y) := by
  simpa only [LinearEquiv.apply_symm_apply] using polar_map Q g hg x (g.symm y)

include hn in
omit [CharZero K] [FiniteDimensional K T] in
theorem Paired.comm (e : Paired Q p q) (hg : ∀ t, Q (g t) = Q t)
    (hp : Stable p g) (hq : Stable q g.symm) (x : T) : g (p x) = p (g x) := by
  apply hn
  ext y
  have he := hp _ (e.pp x)
  calc
    _ = Q.polarBilin (g (p x)) (q y) := by rw [← e.adj,he]
    _ = Q.polarBilin (p x) (g.symm (q y)) := polar_inv Q g hg _ _
    _ = Q.polarBilin x (g.symm (q y)) := by rw [e.adj,hq _ (e.qq _)]
    _ = Q.polarBilin (p (g x)) y := by rw [e.adj,polar_inv Q g hg]

variable (H : Subgroup (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))

omit [FiniteDimensional K T] [CharZero K] in
theorem Image.inverse (hf : Image Q H g) : Image Q H g.symm := by
  obtain ⟨v,hv,ha⟩ := hf
  refine ⟨v⁻¹,H.inv_mem hv,fun t => ?_⟩
  apply v.conj.injective
  change v.conj (v.conj.symm (left Q t)) = _
  rw [LinearEquiv.apply_symm_apply,ha,LinearEquiv.apply_symm_apply]

include hn in
theorem cm_recover (u : C ≃ₗ[K] C) (e : Paired Q p q)
    (proj : Projects Q H) (hu : DoubleComm Q u H) (ha : Action Q u g)
    (hs : ∀ f, Image Q H f → Stable p f ∧ Stable q f) :
    Stable p g ∧ Stable q g := by
  apply Paired.stable Q p q g e
  apply commute_skew Q hn u H g _ (Paired.skew Q p q e) proj hu ha
  intro f hf t
  obtain ⟨v,hvH,hv⟩ := hf
  have ho := Action.orthogonal Q v hv
  have hf' : Image Q H f := ⟨v,hvH,hv⟩
  obtain ⟨h₁,h₂⟩ := hs f hf'
  obtain ⟨h₃,h₄⟩ := hs f.symm (Image.inverse Q f H hf')
  rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,Paired.comm Q hn p q f e ho h₁ h₄,
    Paired.comm Q hn q p f (Paired.flip Q p q e) ho h₂ h₃]

end Nilsson.Kuga
