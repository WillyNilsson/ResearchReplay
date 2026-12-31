module

public import Nilsson.RankCut
public import Nilsson.RankStable

/-! Construct the primitive action algebra using only the ordinary strings
and the subalgebra of algebraic correspondences on total cohomology. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Finset

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] {n : ℕ}
    (S : Strings K E n) (A : Subalgebra ℚ (End K E))

def block (i a b : ℕ) (f : End K (S.root i)) : End K E :=
  (S.inc i a).comp (f.comp (S.pr i b))

omit [Module ℚ E] [IsScalarTower ℚ K E] [CharZero K] in
theorem block_one (i a b : ℕ) : S.block i a b 1 = S.unit i a b := by
  ext
  rfl

omit [Module ℚ E] [IsScalarTower ℚ K E] [CharZero K] in
theorem block_mul (i : ℕ) (hi : i ≤ n) (f g : End K (S.root i)) :
    S.block i 0 (n-i) (f*g) =
      S.block i 0 (n-i) f * S.L^(n-i) * S.block i 0 (n-i) g := by
  ext x
  simp only [block,comp_apply,mul_apply_eq_comp,S.powers _ hi,zero_add,S.same _ hi _ le_rfl]

/-- Endomorphisms of a primitive space whose top-to-bottom blocks are algebraic. -/
def action (hL : S.L ∈ A) (i : ℕ) (hi : i ≤ n) : Actions ℚ K (S.root i) where
  carrier := {f | S.block i 0 (n-i) f ∈ A}
  zero_mem' := by simp [block]
  add_mem' {f g} hf hg := by
    change S.block i 0 (n-i) (f+g) ∈ A
    rw [show S.block i 0 (n-i) (f+g) = S.block i 0 (n-i) f + S.block i 0 (n-i) g by
      ext; simp [block]]
    exact A.add_mem hf hg
  mul_mem' {f g} hf hg := by
    change S.block i 0 (n-i) (f*g) ∈ A
    rw [S.block_mul i hi]
    exact A.mul_mem (A.mul_mem hf (A.pow_mem hL _)) hg
  smul_mem' c {f} hf := by
    change S.block i 0 (n-i) (c • f) ∈ A
    rw [show S.block i 0 (n-i) (c • f) = c • S.block i 0 (n-i) f by
      ext; simp [block, LinearMap.map_smul_of_tower]]
    exact A.smul_mem hf c

theorem mem_action (hL : S.L ∈ A) (i : ℕ) (hi : i ≤ n) (f : End K (S.root i)) :
    f ∈ S.action A hL i hi ↔ S.block i 0 (n-i) f ∈ A := Iff.rfl

omit [Module ℚ E] [IsScalarTower ℚ K E] [CharZero K] in
theorem block_cut {i : ℕ} (hi : i ≤ n) {z : End K E} (hz : S.Lowers z (n-i)) :
    S.rest i * z * S.rest i = S.block i 0 (n-i) (S.acts i z) := by
  apply S.hom_ext
  intro j hj b hb x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,block,comp_apply,comp_apply,
    S.rest_inc i (by omega) _ hj]
  by_cases h : i = j ∧ n-i = b
  · rcases h with ⟨rfl,rfl⟩
    rw [ite_eq_left le_rfl,S.same _ hi _ le_rfl]
    apply S.vec_ext
    intro m hm a ha
    rw [S.pr_rest _ hm _ ha _ (by omega)]
    by_cases h : m = i ∧ a = 0
    · rcases h with ⟨rfl,rfl⟩
      rw [ite_eq_left le_rfl,S.same _ hm _ ha]
      rfl
    rw [S.other _ hm _ ha _ hi 0 (not_and_or.mp h)]
    split
    · exact hz _ hm _ ha _ hi _ le_rfl (by omega) _
    rfl
  rw [S.other _ hi _ le_rfl _ hj b (not_and_or.mp h),map_zero,map_zero]
  split
  · apply S.vec_ext
    intro m hm a ha
    rw [map_zero,S.pr_rest _ hm _ ha _ (by omega)]
    split
    · exact hz _ hm _ ha _ hj _ hb (by omega) _
    rfl
  simp

omit [Module ℚ E] [IsScalarTower ℚ K E] [CharZero K] in
/-- Cut a degree-lowering correspondence by the unprocessed strings.
Degree constraints leave exactly the top to bottom block. -/
theorem cut {i : ℕ} (hi : i ≤ n) {z : End K E} (hz : S.Lowers z (n-i))
    (he : S.acts i z = 1) :
    S.rest i * z * S.rest i = S.unit i 0 (n-i) := by
  rw [S.block_cut hi hz,he,block_one]

omit [Module ℚ E] [IsScalarTower ℚ K E] [CharZero K] in
theorem block_lowers (i : ℕ) (hi : i ≤ n) (f : End K (S.root i)) :
    S.Lowers (S.block i 0 (n-i) f) (n-i) := by
  intro j hj b hb m hm a ha h x
  rw [block,comp_apply,comp_apply]
  by_cases e : i = m ∧ n-i = a
  · exact S.other _ hj _ hb _ hi _ (by omega) _
  rw [S.other _ hi _ le_rfl _ hm _ (not_and_or.mp e),map_zero,map_zero,map_zero]

theorem action_iff (hL : S.L ∈ A) (i : ℕ) (hi : i ≤ n) (hr : S.rest i ∈ A)
    (f : End K (S.root i)) :
    f ∈ S.action A hL i hi ↔ ∃ z ∈ A, S.Lowers z (n-i) ∧ S.acts i z = f := by
  constructor
  · intro hf
    refine ⟨S.block i 0 (n-i) f,hf,S.block_lowers i hi f,?_⟩
    ext x
    simp only [acts,block,comp_apply,S.same _ hi _ le_rfl,S.same _ hi _ (Nat.zero_le _)]
  rintro ⟨z,hz,hl,rfl⟩
  rw [S.mem_action,← S.block_cut hi hl]
  exact A.mul_mem (A.mul_mem hr hz) hr

end Nilsson.CycleRank.Strings
