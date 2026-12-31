module

public import Nilsson.ZariskiMap

/-! The polynomial closure of a group preserving a perfect bilinear
pairing is a group. The inverse is regular on this locus. -/
@[expose] public section
noncomputable section
namespace Nilsson.MatrixClosure
open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem translate (a : GL K V) (p : GL K V → K) (hp : p ∈ poly K V) :
    (fun u => p (a * u)) ∈ poly K V ∧ (fun u => p (u * a)) ∈ poly K V := by
  induction hp using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨x,l,rfl⟩ := h
    exact ⟨entry_mem x (l.comp a.toLinearMap),entry_mem (a x) l⟩
  | algebraMap r => exact ⟨(poly K V).algebraMap_mem r,(poly K V).algebraMap_mem r⟩
  | add _ _ _ _ h g => exact ⟨add_mem h.1 g.1,add_mem h.2 g.2⟩
  | mul _ _ _ _ h g => exact ⟨mul_mem h.1 g.1,mul_mem h.2 g.2⟩

theorem product (H : Subgroup (GL K V)) {a b : GL K V} (ha : Locus H a) (hb : Locus H b) :
    Locus H (a * b) := by
  intro p hp hz
  apply ha _ (translate b p hp).2
  intro u hu
  exact hb _ (translate u p hp).1 (fun v hv => hz _ (H.mul_mem hu hv))

variable (D : V ≃ₗ[K] Dual K V)

theorem inverse_poly :
    poly K V ≤ factors (fun g u : GL K V => g = u⁻¹ ∧ ∀ x y, D (u x) (u y) = D x y) := by
  apply Algebra.adjoin_le
  rintro f ⟨x,l,rfl⟩
  refine ⟨_,entry_mem (D.symm l) (D.toLinearMap.flip x),?_⟩
  rintro g u ⟨rfl,hu⟩
  have he := hu (D.symm l) (u.symm x)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at he
  exact he.symm

variable [FiniteDimensional K V] (H : Subgroup (GL K V))
    (hH : ∀ a ∈ H, ∀ x y, D (a x) (a y) = D x y)

include hH in
theorem inverse {a : GL K V} (ha : Locus H a) : Locus H a⁻¹ := by
  intro p hp hz
  obtain ⟨q,hq,e⟩ := inverse_poly D hp
  rw [e a⁻¹ a ⟨rfl,pairing _ _ ha D.toLinearMap hH⟩]
  apply ha _ hq
  intro u hu
  rw [← e u⁻¹ u ⟨rfl,hH u hu⟩]
  exact hz _ (H.inv_mem hu)

def hull : Subgroup (GL K V) where
  carrier := {u | Locus H u}
  one_mem' := basic _ _ H.one_mem
  mul_mem' := product H
  inv_mem' := inverse D H hH

theorem hull_iff (u : GL K V) : u ∈ hull D H hH ↔ Locus H u := Iff.rfl

end Nilsson.MatrixClosure

