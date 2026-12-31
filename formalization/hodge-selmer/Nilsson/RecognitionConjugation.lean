module

public import Nilsson.RecognitionPivot

/-! A subspace stable under all coefficient conjugates is spanned by
its rational vectors when the fixed field is the ground field. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module

variable {k K I : Type*} [Field k] [Field K] [Algebra k K] [Fintype I]

open scoped Classical
variable (U : Submodule K (I → K))

theorem pivot (hf : FixedField k K) (hs : ConjugateStable U k)
    (x : I → K) (hx : x ∈ U) (hne : x ≠ 0) :
    ∃ (y : I → k) (i : I), base K y ∈ U ∧ nz (base K y) ⊆ nz x ∧ base K y i = 1 := by
  obtain ⟨z,hz,hz',hsub,hmin⟩ := minimal U x hx hne
  obtain ⟨i,hi⟩ := chosen z hz'
  let w := (z i)⁻¹ • z
  have hw : w ∈ U := U.smul_mem _ hz
  have hwi : w i = 1 := inv_mul_cancel₀ ((mem_nz _ _).mp hi)
  have he (j) (hj : j ∉ nz z) : w j = 0 := by
    have e : z j = 0 := by_contra fun h => hj ((mem_nz _ _).mpr h)
    rw [show w j = (z i)⁻¹ * z j from rfl,e,mul_zero]
  have hg (σ : K ≃ₐ[k] K) : σ ∘ w = w := by
    apply sub_eq_zero.mp
    apply hmin _ (U.sub_mem (hs σ w hw) hw)
    constructor
    · intro j hj
      by_contra e
      apply (mem_nz _ _).mp hj
      rw [Pi.sub_apply,Function.comp_apply,he _ e,map_zero,sub_zero]
    · intro hh
      apply (mem_nz _ _).mp (hh hi)
      rw [Pi.sub_apply,Function.comp_apply,hwi,map_one,sub_self]
  choose y hy using fun j => hf (w j) (fun σ => congrFun (hg σ) j)
  refine ⟨y,i,?_⟩
  rw [show base K y = w from funext hy]
  refine ⟨hw,?_,hwi⟩
  intro j hj
  apply hsub
  by_contra e
  exact (mem_nz _ _).mp hj (he _ e)

theorem scalar_descent (hf : FixedField k K) (hs : ConjugateStable U k) (x : I → K)
    (hx : x ∈ U) :
    x ∈ Submodule.span K (base K '' {y : I → k | base K y ∈ U}) := by
  let S := Submodule.span K (base K '' {y : I → k | base K y ∈ U})
  change x ∈ S
  suffices he : ∀ m : ℕ, ∀ u ∈ U, (nz u).card = m → u ∈ S from he _ x hx rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u hu hem
    by_cases h : u = 0
    · rw [h]; exact S.zero_mem
    obtain ⟨y,i,hy,hsu,hi⟩ := pivot U hf hs u hu h
    have him : i ∈ nz u := hsu ((mem_nz _ _).mpr (by rw [hi]; exact one_ne_zero))
    have hh := Finset.card_lt_card (erase u _ i him hi hsu)
    rw [hem] at hh
    have he := ih _ hh _ (U.sub_mem hu (U.smul_mem _ hy)) rfl
    have hy' : base K y ∈ S := Submodule.subset_span ⟨y,hy,rfl⟩
    exact (sub_add_cancel u (u i • base K y)) ▸ S.add_mem he (S.smul_mem (u i) hy')

end Nilsson.Recognition

