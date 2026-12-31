module

public import Nilsson.ZariskiTest

/-! The projection into the second representation is polynomial
when restricted to transformations preserving a perfect pairing. -/
@[expose] public section
noncomputable section
namespace Nilsson.MatrixClosure
open Module LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable (R : GL K V → GL K W → Prop)

theorem image_locus (hr : poly K W ≤ factors (fun g u => R u g))
    (S : Set (GL K V)) (hs : ∀ a ∈ S, ∃ b, R a b)
    {u : GL K V} {v : GL K W} (hu : Locus S u) (he : R u v) :
    Locus {b | ∃ a ∈ S, R a b} v := by
  intro f hf hzero
  obtain ⟨p,hp,e⟩ := hr hf
  rw [e v u he]
  apply hu p hp
  intro a ha
  obtain ⟨b,hb⟩ := hs a ha
  exact (e b a hb).symm.trans (hzero b ⟨a,ha,hb⟩)

variable [FiniteDimensional K V] (D : V ≃ₗ[K] Dual K V)

theorem conjugate (X : End K V) (x : V) (l : Dual K V) :
    ∃ p ∈ poly K V, ∀ u : GL K V, (∀ a b, D (u a) (u b) = D a b) →
      l (u.conj X x) = p u := by
  let b := finBasis K V
  let p := ∑ i, entry (D.symm (b.coord i)) (D.toLinearMap.flip x) * entry (X (b i)) l
  have hp : p ∈ poly K V :=
    Subalgebra.sum_mem _ (fun i _ => mul_mem (entry_mem _ _) (entry_mem _ _))
  refine ⟨p,hp,?_⟩
  intro u hu
  have he (i) : entry (D.symm (b.coord i)) (D.toLinearMap.flip x) u =
      b.repr (u.symm x) i := by
    have e := hu (D.symm (b.coord i)) (u.symm x)
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at e
    exact e
  have e := congrArg (fun z => l (u (X z))) (b.sum_repr (u.symm x))
  simp only [map_sum,map_smul,smul_eq_mul] at e
  unfold p
  simp only [LinearEquiv.conj_apply_apply,Finset.sum_apply,Pi.mul_apply,he]
  exact e.symm

end Nilsson.MatrixClosure
