module

public import Nilsson.RankGraded

/-! The algebra of operators zL on one whole grade of X, as in equation
endo. Here z is algebraic on total cohomology and lowers degree by two. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Finset

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] {n : ℕ}
    (S : Strings K E n) (A : Subalgebra ℚ (End K E)) (hL : S.L ∈ A)

def full (hL : S.L ∈ A) (r : ℕ) : Actions ℚ K (S.grade r) where
  carrier := {f | ∃ z ∈ A, S.Lowers z 1 ∧ ∀ x : S.grade r, (f x).val = z (S.L x)}
  zero_mem' := by
    refine ⟨0,A.zero_mem,?_,fun _ => rfl⟩
    intro i hi a ha j hj b hb e x
    simp
  add_mem' {f g} hf hg := by
    obtain ⟨z,hz,hl,he⟩ := hf
    obtain ⟨w,hw,hm,hf⟩ := hg
    refine ⟨z+w,A.add_mem hz hw,?_,?_⟩
    · intro i hi a ha j hj b hb e x
      rw [LinearMap.add_apply,map_add,hl _ hi _ ha _ hj _ hb e,hm _ hi _ ha _ hj _ hb e,add_zero]
    intro x
    change (f x).val + (g x).val = _
    rw [LinearMap.add_apply,he,hf]
  mul_mem' {f g} hf hg := by
    obtain ⟨z,hz,hl,he⟩ := hf
    obtain ⟨w,hw,hm,hf⟩ := hg
    refine ⟨z*S.L*w,A.mul_mem (A.mul_mem hz hL) hw,S.lower_mul hl hm,?_⟩
    intro x
    rw [mul_apply_eq_comp,he,hf,mul_apply_eq_comp,mul_apply_eq_comp]
  smul_mem' c {f} hf := by
    obtain ⟨z,hz,hl,he⟩ := hf
    refine ⟨c • z,A.smul_mem hz c,?_,?_⟩
    · intro i hi a ha j hj b hb e x
      rw [LinearMap.smul_apply,LinearMap.map_smul_of_tower,hl _ hi _ ha _ hj _ hb e,smul_zero]
    intro x
    change c • (f x).val = _
    rw [LinearMap.smul_apply,he]

theorem mem_full (r : ℕ) (f : End K (S.grade r)) :
    f ∈ S.full A hL r ↔ ∃ z ∈ A, S.Lowers z 1 ∧
      ∀ x : S.grade r, (f x).val = z (S.L x) := Iff.rfl

theorem realizes (r : ℕ) {z : End K E} (hz : z ∈ A) (hl : S.Lowers z 1) :
    ∃ f ∈ S.full A hL r, ∀ x : S.grade r, (f x).val = z (S.L x) := by
  let f := (z.comp (S.L.comp (S.grade r).subtype)).codRestrict (S.grade r)
    (fun x => S.lower_act hl (S.raise_act x.2))
  exact ⟨f,⟨z,hz,hl,fun _ => rfl⟩,fun _ => rfl⟩

end Nilsson.CycleRank.Strings
