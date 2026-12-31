module

public import Nilsson.RankStrings

/-! Isolating an inverse by degree and splitting off all its translates. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Finset

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {n : ℕ}
    (S : Strings K E n)

/-- A correspondence lowering cohomological degree by 2d. -/
def Lowers (z : End K E) (d : ℕ) : Prop :=
  ∀ i ≤ n, ∀ a ≤ n-i, ∀ j ≤ n, ∀ b ≤ n-j,
    i + 2*a + 2*d ≠ j + 2*b → ∀ x, S.pr i a (z (S.inc j b x)) = 0

def acts (i : ℕ) (z : End K E) : End K (S.root i) :=
  (S.pr i 0).comp (z.comp (S.inc i (n-i)))

theorem translate {i : ℕ} (hi : i ≤ n) (a b : ℕ) (hb : b ≤ n-i) :
    S.L^a * S.unit i 0 (n-i) * S.L^(n-i-b) = S.unit i a b := by
  apply S.hom_ext
  intro j hj c _ x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,unit,unit,comp_apply,comp_apply,
    S.powers j hj]
  by_cases h : i = j ∧ b = c
  · rcases h with ⟨rfl,rfl⟩
    rw [Nat.add_sub_of_le hb,S.same _ hi _ le_rfl,S.same _ hi _ hb,
      S.powers i hi,zero_add]
  rw [S.other _ hi _ le_rfl _ hj _ (by omega),map_zero,map_zero,
    S.other _ hi _ hb _ hj c (not_and_or.mp h),map_zero]

theorem isolate {i : ℕ} (hi : i ≤ n) :
    S.rest i * S.L^(n-i) * S.rest i = S.unit i (n-i) 0 := by
  apply S.hom_ext
  intro j hj b hb x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,unit,comp_apply,S.rest_inc i (by omega) _ hj]
  by_cases h : i = j ∧ 0 = b
  · rcases h with ⟨rfl,rfl⟩
    rw [ite_eq_left le_rfl,S.same _ hi _ (Nat.zero_le _),S.powers _ hi,zero_add,
      S.rest_inc i (by omega) _ hi,ite_eq_left le_rfl]
  rw [S.other _ hi _ (Nat.zero_le _) _ hj b (not_and_or.mp h),map_zero]
  split
  · rw [S.powers _ hj,S.stop _ hj _ (by omega),map_zero]
  simp

end Nilsson.CycleRank.Strings
